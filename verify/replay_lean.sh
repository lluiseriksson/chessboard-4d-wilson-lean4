#!/usr/bin/env bash
# Lean checks for the review package.  Nothing is written outside a scratch directory.
#
#   sources     compare lean/ byte for byte with the pinned Git objects
#               (needs the upstream worktree, see SPINE_ROOT)
#   signatures  run the type, definition, closure and inventory queries
#               against an existing compiled copy of the project modules
#   all         compile the 119 shipped modules and the root from lean/,
#               replay all 120 with leanchecker, then run every query
#   upstream    earlier focused check inside a copy of the upstream build:
#               recompile the five changed modules, rerun the upstream audit
#
# PACKAGES  Lake package directory holding the compiled pinned Mathlib
#           (default: lean/.lake/packages if present, else the upstream one)
# OLEANS    compiled project modules for `signatures`
#           (default: lean/.lake/build/lib/lean if present, else upstream)
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0 LEAN_NUM_THREADS=2 LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$base")
{
  read -r tree sha subtree
  read -r toolchain version
  read -r library revision
  read -r manifest digest
} < "$base/revisions.tsv"
repo="${SPINE_ROOT:-/srv/work/pc-main/eriksson-prog-spine}/$tree"
mode=${1:-all}
case "$mode" in sources|signatures|all|upstream) ;; *) exit 2 ;; esac
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
test "$(cat "$root/lean/lean-toolchain")" = "$toolchain"
echo "$digest  $root/lean/$manifest" | sha256sum --strict -c - > /dev/null
git_read() { git --no-optional-locks -C "$repo" "$@"; }

pinned_tree() {
    repo=$(realpath "$repo")
    test "$(git_read rev-parse "$sha:YangMills")" = "$subtree"
    git_read diff --exit-code "$sha" -- YangMills YangMillsCore.lean lean-toolchain lakefile.lean "$manifest"
    git_read show "$sha:audits/FABLE_CHESSBOARD_CHECK.lean" > Audit.lean
    git_read show "$sha:audits/FABLE_CHESSBOARD_AXIOMS.txt" > original.txt
    cmp original.txt "$base/oracles/core.txt"
}

if [[ $mode == sources ]]; then
    pinned_tree
    count=0
    while IFS= read -r file; do
        case "$file" in lakefile.lean|ChessboardPaper.lean) continue ;; esac
        git_read show "$sha:$file" | cmp - "$root/lean/$file"
        count=$((count+1))
    done < <(cd "$root/lean" && find . -type f -not -path './.lake/*' | sed 's#^\./##' | LC_ALL=C sort)
    echo "Verified source tree $subtree at $sha"
    echo "Matched $count shipped files with the pinned Git objects"
    exit 0
fi

export LEAN_SYSROOT="${LEAN_429_ROOT:-${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.29.0-rc6}"
export PATH="$LEAN_SYSROOT/bin:$PATH"
lean --version | grep -F "$version"
if [[ -z ${PACKAGES:-} ]]; then
    if [[ -d $root/lean/.lake/packages ]]; then PACKAGES=$root/lean/.lake/packages
    else PACKAGES=$repo/.lake/packages; fi
fi
test "$(git -C "$PACKAGES/$library" rev-parse HEAD)" = "$revision"
deps=$(printf '%s:' "$PACKAGES"/*/.lake/build/lib/lean)

run_queries() {
    local file
    for file in "$@"; do
        lean "$base/$file.lean" > result.txt
        cmp result.txt "$base/$file.txt"
        echo "Matched $file.txt"
    done
}

case "$mode" in
signatures)
    if [[ -z ${OLEANS:-} ]]; then
        if [[ -d $root/lean/.lake/build/lib/lean ]]; then OLEANS=$root/lean/.lake/build/lib/lean
        else OLEANS=$repo/.lake/build/lib/lean; fi
    fi
    cp "$root/lean/ChessboardPaper.lean" .
    export LEAN_PATH="$deps$OLEANS:$scratch"
    lean -o ChessboardPaper.olean ChessboardPaper.lean
    run_queries signatures/chessboard signatures/definitions definitions/closure oracles/modules
    ;;
all)
    mkdir src
    tar -C "$root/lean" --exclude=./.lake --exclude=./lakefile.lean -cf - . | tar -xf - -C src
    cd src
    python3 -W error "$base/build_lean.py" . > Makefile
    export LEAN_PATH="$deps$scratch/src"
    make -j"${JOBS:-4}" > ../build.txt 2>&1 || { tail -40 ../build.txt; exit 1; }
    if grep -E '(^|[^a-z])error:|declaration uses .sorry' ../build.txt; then exit 1; fi
    echo "Compiled $(grep -c '^compiling ' ../build.txt) modules from lean/"
    find . -name '*.olean' | sed 's#^\./##; s#\.olean$##; s#/#.#g' | LC_ALL=C sort > ../modules.txt
    mkdir ../replay
    xargs -P "${JOBS:-4}" -I{} sh -c 'leanchecker --verbose "$1" > "../replay/$1.txt"' _ {} < ../modules.txt
    while IFS= read -r module; do
        cat "../replay/$module.txt"
    done < ../modules.txt > ../kernel-replay.txt
    cmp ../kernel-replay.txt "$base/oracles/kernel-replay.txt"
    echo "Replayed $(wc -l < ../kernel-replay.txt) modules with leanchecker"
    cd ..
    run_queries signatures/chessboard signatures/definitions definitions/closure \
        oracles/modules oracles/theorems
    ;;
upstream)
    pinned_tree
    test "$(cat "$repo/lean-toolchain")" = "$toolchain"
    # Keep unchanged dependencies, remove all five target objects before elaborating.
    cp -R "$repo/.lake/build/lib/lean/YangMills" .
    modules=(ChessboardAbstract ReflectionPositivityProduct BalabanChessboard BalabanReflection BalabanChessboardProof)
    for name in "${modules[@]}"; do
        file=YangMills/RG/$name
        rm -f "$file.olean"
        git_read show "$sha:$file.lean" > "$file.lean"
    done
    git_read show "$sha:YangMillsCore.lean" > YangMillsCore.lean
    export LEAN_PATH="$deps$scratch"
    for name in "${modules[@]}"; do
        file=YangMills/RG/$name
        echo "Compiling $file"
        lean -o "$file.olean" "$file.lean"
    done
    lean -o YangMillsCore.olean YangMillsCore.lean
    lean Audit.lean > core.txt
    cmp core.txt original.txt
    head -2 core.txt
    ;;
esac
