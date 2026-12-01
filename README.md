# Homotopy Type Theory and Dependent Sequent Calculus

The paper proves a strict isomorphism between the syntactic categories with families of a dependent sequent calculus and a specified axiomatic HoTT. Local proof transformations characterize judgmental equality. The comparison extends to higher localizations, general higher inductive-inductive signatures in a specified language, and a CCHM-style cubical calculus.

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

Cite the English main edition with the tag of the release you read. The pinned citation is in [CITATION.cff](CITATION.cff).

The original manuscript text and mathematical content in the Typst sources and PDFs are dedicated under [CC0 1.0 Universal](LICENSE-CC0). The Typst implementation, Lean code, build scripts, and GitHub Actions workflow are licensed under the [MIT License](LICENSE).

## Mathematical results

- **Dependent types.** The syntactic categories with families are strictly isomorphic for the specified language with dependent products, dependent sums, identity types, and axiomatic univalence. The simply typed restriction recovers Gentzen–Mints–Zucker duality in fixed contexts.
- **Higher localization.** Derived sections of identity telescopes compute iterated path spaces with fixed boundaries and identify those paths with the corresponding higher homotopies in localized mapping spaces.
- **Higher inductive signatures.** The paper proves the syntactic comparison for the Kaposi–Kovács grammar and homotopy initiality in Grothendieck ∞-toposes. Lean verifies the stated cubical checkers and model comparisons, including principal dependency windows and transport of checked declarations and raw dependencies under bijections of external branch choices.
- **Cubical reduction.** The comparison preserves faces, Kan composition, Glue, the Russell universe, and the cubical circle. For the certified written relation, the joint completion is strongly normalizing and confluent and produces cut-free native readbacks. Its joins reflect the original certified conversion. The paper also gives counterexamples to termination, confluence, and cut elimination for the original raw directed relation.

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

## Check the Lean formalization

With Python 3.9 or newer and [Elan](https://github.com/leanprover/elan), run from the repository root.

```sh
python3 scripts/check-lean.py
```

The script uses Lean 4.36.0, discovers local imports, and checks every module in a temporary build directory. Pass `-j 1` for a sequential build. See the [Lean module guide](formalization/README.md) for theorem and implementation references.

## Source layout

- [paper/main.typ](paper/main.typ) selects the edition and is the entry point for all four PDFs.
- [paper/editions/](paper/editions/) keeps each translation's `front-matter.typ` alongside its section files. The editions follow the section order in [paper/main.typ](paper/main.typ).
- [paper/layout.typ](paper/layout.typ) defines the shared Typst template settings and typography. [paper/math/](paper/math/) contains the shared notation and displayed formulas, and [paper/references.bib](paper/references.bib) supplies the bibliography.
