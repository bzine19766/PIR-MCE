#!/bin/sh
# Build the self-contained PIR session; run from this folder, on Windows in the Cygwin terminal of Isabelle2025-2.
isabelle build -v -d . PIR_Standalone 2>&1 | tee build_log.txt
echo "---- errors ----"
grep -n -A8 "\*\*\*" build_log.txt | head -150
