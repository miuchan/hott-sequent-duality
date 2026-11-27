# Homotopy Type Theory and Dependent Sequent Calculus

The paper proves a strict isomorphism between the syntactic categories with families of a dependent sequent calculus and a specified axiomatic HoTT. Local proof transformations characterize judgmental equality. The comparison extends to higher localizations, selected higher inductive types, and a specified CCHM-style cubical calculus.

本文证明依赖相继式演算与指定 HoTT 之间的严格语法同构，并研究局部化后的映射空间、高阶归纳类型和立方演算中的单价运输。

## Read the paper

The four editions share the topic order, core formulas, and bibliography. Download the PDFs from the [latest GitHub Release](https://github.com/miuchan/hott-sequent-duality/releases/latest).

| Edition | PDF download | Typst source |
| --- | --- | --- |
| English (main edition) | [Read](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent.pdf) | [en/](paper/editions/en/) |
| 简体中文 | [阅读](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-zh.pdf) | [zh/](paper/editions/zh/) |
| 日本語 | [読む](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-ja.pdf) | [ja/](paper/editions/ja/) |
| Esperanto | [Legi](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-eo.pdf) | [eo/](paper/editions/eo/) |

Each edition presents the definitions, worked examples, and proof arguments in the relevant sections of the paper.

## Citation and licenses

Cite the English edition with the tag of the release you read. The recommended citation for the current public release is in [CITATION.cff](CITATION.cff).

The original manuscript text and mathematical content in the Typst sources and PDFs are dedicated under [CC0 1.0 Universal](LICENSE-CC0). The Typst implementation, build scripts, and GitHub Actions workflow are licensed under the [MIT License](LICENSE).

## Mathematical results

- **Simple types and fixed contexts.** The implicational calculus recovers the fixed-context categories and translation in the original Gentzen–Mints–Zucker theorem.
- **Dependent types and axiomatic univalence.** Explicit cuts and dependent left rules give a strict isomorphism preserving dependent products, dependent sums, identity types with path induction, and a Tarski universe with its univalence axiom.
- **Higher localization and mapping spaces.** The Rezk model gives the localization comparison. Derived sections of identity telescopes compute iterated path spaces with fixed boundaries in the localized mapping spaces.
- **Higher inductive types.** The isomorphism extends to the circle, finite directed graphs, parameterized homotopy pushouts, and finite positive-dimensional spheres.
- **Cubical type theory.** The CCHM-style comparison preserves faces, Kan composition, Glue, and the cubical circle. It includes terminating structural preparation, simulation of the specified computation rules, and an explicit transport computation for the chosen univalence path. Strong normalization and unrestricted cut elimination require further reduction arguments.

## Build the PDFs

The editions were verified with **Typst 0.15.1**. They use [clean-math-paper 0.2.8](https://typst.app/universe/package/clean-math-paper/). Typst needs network access to fetch the package and its dependencies on a cold cache. The editions use built-in Latin and math fonts. For Chinese and Japanese, install a Simplified Chinese serif font and a Japanese serif font. The defaults are **Songti SC** and **Hiragino Mincho ProN** on macOS.

From the repository root, build all four PDFs into `output/pdf/`.

```sh
./scripts/build-paper.sh
```

Set these variables to choose a compiler path and local fonts.

```sh
TYPST=/path/to/typst \
  FONT_ZH="Noto Serif CJK SC" \
  FONT_JA="Noto Serif CJK JP" \
  ./scripts/build-paper.sh
```

For a single edition, use `paper/main.typ`. The accepted values of `lang` are `en`, `zh`, `ja`, and `eo`. English is the default.

```sh
mkdir -p output/pdf
typst compile paper/main.typ output/pdf/hott-sequent.pdf
typst compile --input lang=zh paper/main.typ output/pdf/hott-sequent-zh.pdf
```

For a single Chinese or Japanese build, use `--input "cjk=FONT NAME"` to choose a different font. Run `typst fonts` for the installed family names.

To set the displayed paper date locally, use `PAPER_DATE=2026-11-28 ./scripts/build-paper.sh`, or pass `--input paper-date=2026-11-28` to `typst compile`. Use the `YYYY-MM-DD` format.

The [GitHub Actions workflow](.github/workflows/paper.yml) builds the four editions on pushes to `main` and to `v*` tags. It uses the checked-out revision’s committer timestamp for PDF metadata and the corresponding calendar date in `Asia/Shanghai` for the displayed date. A successful tagged build publishes all four PDFs to the GitHub Release for that tag.

## Source layout

- [paper/main.typ](paper/main.typ) selects the edition and is the entry point for all four PDFs.
- [paper/editions/](paper/editions/) keeps each translation's `front-matter.typ` alongside its section files. The editions follow the section order in [paper/main.typ](paper/main.typ).
- [paper/layout.typ](paper/layout.typ) defines the shared Typst template settings and typography. [paper/math/](paper/math/) contains the shared notation and displayed formulas, and [paper/references.bib](paper/references.bib) supplies the bibliography.
