#!/bin/sh
# Check the solution independently of the stand-alone Comparator Challenge.
set -eu
cd "$(dirname "$0")"
: "${LEAN_NUM_THREADS:=2}"
export LEAN_NUM_THREADS
mkdir -p .lake
lake build Solution Audit.Check
check_module() {
    source_file=$1
    expected_file=$2
    report=$3
    if ! lake env lean -DwarningAsError=true "$source_file" >"$report" 2>&1; then
        cat "$report" >&2
        exit 1
    fi
    cmp "$expected_file" "$report"
    expected=$(grep -c '^#print axioms ' "$source_file")
    found=$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$report")
    if [ "$found" -ne "$expected" ]; then
        echo "Unexpected axiom report in $source_file." >&2
        exit 1
    fi
    printf '%s passed %s axiom checks.\n' "$source_file" "$expected"
}
check_module Check.lean CHECKED.txt .lake/weighted-rectangle-check.txt
check_module Audit/Check.lean Audit/CHECKED.txt .lake/weighted-rectangle-audit.txt
lake env leanchecker --fresh -v Audit.Check
echo 'The two sets of checks and the fresh kernel replay passed.'
