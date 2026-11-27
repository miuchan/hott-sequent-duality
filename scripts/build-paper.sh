#!/bin/sh
set -eu

repository=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
typst_bin=${TYPST:-typst}
output="$repository/output/pdf"
mkdir -p "$output"
stage=$(mktemp -d "$output/.build.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

compile() {
  locale=$1
  filename=$2
  cjk_font=$3
  set --
  if [ -n "$cjk_font" ]; then
    set -- "$@" --input "cjk=$cjk_font"
  fi
  if [ -n "${PAPER_DATE:-}" ]; then
    set -- "$@" --input "paper-date=$PAPER_DATE"
  fi
  "$typst_bin" compile --root "$repository" --input "lang=$locale" "$@" \
    "$repository/paper/main.typ" "$stage/$filename"
}

compile en hott-sequent.pdf ""
compile zh hott-sequent-zh.pdf "${FONT_ZH:-}"
compile ja hott-sequent-ja.pdf "${FONT_JA:-}"
compile eo hott-sequent-eo.pdf ""
for filename in hott-sequent.pdf hott-sequent-zh.pdf hott-sequent-ja.pdf hott-sequent-eo.pdf; do
  mv -f -- "$stage/$filename" "$output/$filename"
  printf '%s\n' "$output/$filename"
done
