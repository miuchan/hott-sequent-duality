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

## Mathematical results

- **Simple types and fixed contexts.** The implicational calculus recovers the fixed-context categories and translation in the original Gentzen–Mints–Zucker theorem.
- **Dependent types and axiomatic univalence.** Explicit cuts and dependent left rules give a strict isomorphism preserving dependent products, dependent sums, identity types with path induction, and a Tarski universe with its univalence axiom.
- **Higher localization and mapping spaces.** The Rezk model gives the localization comparison. Derived sections of identity telescopes compute iterated path spaces with fixed boundaries in the localized mapping spaces.
- **Higher inductive types.** The isomorphism extends to the circle, finite directed graphs, parameterized homotopy pushouts, and finite positive-dimensional spheres.
- **Cubical type theory.** The CCHM-style comparison preserves faces, Kan composition, Glue, and the cubical circle. It includes terminating structural preparation, simulation of the specified computation rules, and an explicit transport computation for the chosen univalence path. Strong normalization and unrestricted cut elimination require further reduction arguments.

## Build the PDFs

The editions were verified with **Typst 0.15.1**. They use built-in Latin and math fonts. For Chinese and Japanese, install a Simplified Chinese serif font and a Japanese serif font. The defaults are **Songti SC** and **Hiragino Mincho ProN** on macOS.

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

The [GitHub Actions workflow](.github/workflows/paper.yml) builds the four editions on pushes to `main` and to `v*` tags. A successful tagged build publishes all four PDFs to the GitHub Release for that tag.

## Source layout

- [paper/main.typ](paper/main.typ) selects the edition and is the entry point for all four PDFs.
- [paper/editions/](paper/editions/) contains the topic files for each edition. Corresponding topics use matching labels.
- [paper/shared/](paper/shared/) holds the layout, localized front matter, common notation, and shared mathematical displays. [paper/references.bib](paper/references.bib) supplies the bibliography.
- [paper/supplement/main.typ](paper/supplement/main.typ) builds the mathematical supplement, which gives the full rule tables, typing checks, and derivations by topic. Compile it with `typst compile --root . paper/supplement/main.typ /tmp/hott-sequent-supplement.pdf`.
