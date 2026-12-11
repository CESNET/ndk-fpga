#!/bin/sh
#
# Checks the commit messages in the range BASE..HEAD with commitlint.
# When BASE equals HEAD, it checks the last commit only.
#
# Usage: commitlint.sh BASE HEAD

BASE="$1"
HEAD="$2"

if [ "$BASE" = "$HEAD" ]; then
	echo "BASE equals HEAD, checking the last commit only"
	npx commitlint --extends '@commitlint/config-conventional' --last
else
	npx commitlint --extends '@commitlint/config-conventional' --from "$BASE" --to "$HEAD"
fi
