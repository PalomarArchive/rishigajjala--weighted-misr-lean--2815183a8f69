#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN_NUM_THREADS:=2}"
export LEAN_NUM_THREADS
mkdir -p .lake
lake build Solution
log=.lake/weighted-rectangle-check.txt
if ! lake env lean -DwarningAsError=true Check.lean >"$log" 2>&1; then
    cat "$log"
    exit 1
fi
cat "$log"
expected=$(grep -c '^#print axioms ' Check.lean)
awk -v expected="$expected" '
  /depends on axioms:/ {
     count++
     sub(/^.*depends on axioms: */,"")
     gsub(/[\[\],]/," ")
     for (i=1; i<=NF; i++)
         if ($i!="propext" && $i!="Classical.choice" && $i!="Quot.sound") bad=1
  }
  /does not depend on any axioms/ {count++}
  END {
    if (count!=expected || bad) {
        print "Unexpected axiom report. Inspect the log in .lake."
        exit 1
    }
    print count, "axiom checks passed."
  }
' "$log"
lake env leanchecker -v --fresh Solution
echo 'Theorem statements and fresh kernel replay passed.'
