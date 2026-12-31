: "${MATHLIB_ROOT:?supply absolute path to the v4.19.0 Mathlib tree}"
if [[ "$MATHLIB_ROOT" != /* || "$MATHLIB_ROOT" == *:* || "$MATHLIB_ROOT" == *[[:space:]]* ]]; then
  echo 'Use an absolute MATHLIB_ROOT without spaces or colons.' >&2
  exit 1
fi
libs=("$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean "$MATHLIB_ROOT"/.lake/build/lib/lean)
export LEAN_PATH="$(IFS=:; echo "${libs[*]}"):."
