#!/usr/bin/env bash
# Run from the project root. Auxiliary files stay inside the project.
set -euo pipefail
out=.paper-build
mkdir -p "$out"
export TMPDIR="$PWD/$out" TEMP="$PWD/$out" TMP="$PWD/$out"
# A fixed date makes PDF metadata reproducible for identical TeX installations.
export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1
tex_pass () {
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" \
    "$1" > "$out/$2.log" || { tail -24 "$out/$2.log"; exit 1; }
}
tex_pass submission/strip.tex diagram
tex_pass submission/positions.tex positions
pdftocairo -png -singlefile -r 185 "$out/positions.pdf" submission/positions
pdftocairo -png -singlefile -r 185 "$out/strip.pdf" submission/strip
# Use the vector figure in the PDF and its PNG rendering in the Markdown source.
sed 's|(strip.png)|(.paper-build/strip.pdf)|g;s|(positions.png)|(.paper-build/positions.pdf)|g' submission/proof.md | \
  sed '/^## References$/i\\\clearpage\n' | \
  pandoc --from=markdown+tex_math_dollars --standalone -M lang=en-US \
  -V 'geometry:a4paper,margin=25mm,headsep=6mm' -V fontsize=11pt -V colorlinks=true \
  -H submission/style.tex --to=latex -o "$out/proof.tex"
tex_pass "$out/proof.tex" pass1
tex_pass "$out/proof.tex" pass2
if grep -E 'Overfull|Missing character|undefined references' "$out/pass2.log"; then
  exit 1
fi
cp "$out/proof.pdf" proof.pdf

# The guide follows the proof, with one short section per page.
sed '/^## \([2-9]\|1[0-4]\)\./i\\\clearpage\n' submission/guide.md | \
  sed 's|^!.*(strip.png)$|\\noindent\\makebox[\\linewidth]{\\includegraphics[width=.70\\linewidth]{.paper-build/strip.pdf}}|' | \
  sed 's|^!.*(positions.png)$|\\noindent\\makebox[\\linewidth]{\\includegraphics[width=.65\\linewidth]{.paper-build/positions.pdf}}|' | \
  pandoc --from=markdown+tex_math_dollars+raw_tex --standalone -M lang=en-US \
  -V 'geometry:a4paper,margin=24mm,headsep=6mm' -V fontsize=11pt -V colorlinks=true \
  -H submission/guide-style.tex --to=latex -o "$out/guide.tex"
tex_pass "$out/guide.tex" guide-pass1
tex_pass "$out/guide.tex" guide-pass2
if grep -E 'Overfull|Missing character|undefined references|LaTeX Warning' "$out/guide-pass2.log"; then
  exit 1
fi
cp "$out/guide.pdf" guide.pdf
