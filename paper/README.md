# Paper

Build (the same latexmk/pdfLaTeX build CI runs in `.github/workflows/paper.yml`), from the repository root:

```sh
nix develop .#paper
cd paper && latexmk -pdf main.tex
```

Commit the rebuilt `main.pdf` with every change to `main.tex` or `refs.bib`; CI fails otherwise. GitHub Pages serves a PDF built from source.

arXiv: primary category cs.DS, cross-listed to cs.IR and cs.LO. License CC BY 4.0 ([LICENSE](LICENSE)).
