# Homotopy Type Theory and Dependent Sequent Calculus

The paper proves a strict syntactic isomorphism between a dependent sequent calculus and a specified axiomatic homotopy type theory. It relates local proof transformations to judgmental equality and studies the corresponding mapping spaces, selected higher inductive types, and a CCHM-style cubical calculus.

本文证明依赖相继式演算与指定 HoTT 的严格语法同构，并研究局部化中的映射空间、选定的高阶归纳类型和立方演算。

## Read the paper

The four editions share their mathematical scope, section order, and bibliography. The English edition is the main edition. The following links point to the [latest GitHub release](https://github.com/miuchan/hott-sequent-duality/releases/latest).

| Edition | PDF | Typst source |
| --- | --- | --- |
| English | [Read](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent.pdf) | [en](paper/editions/en/) |
| 简体中文 | [阅读](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-zh.pdf) | [zh](paper/editions/zh/) |
| 日本語 | [読む](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-ja.pdf) | [ja](paper/editions/ja/) |
| Esperanto | [Legi](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-eo.pdf) | [eo](paper/editions/eo/) |

## Mathematical scope

- **Simply typed and dependent calculi.** The fixed-context implicational comparison recovers Gentzen–Mints–Zucker. The dependent comparison preserves the chosen context extensions, dependent products and sums, identity types, and the specified universe with axiomatic univalence.
- **Localization.** The localization comparison identifies derived sections of iterated identity types with paths and higher paths in mapping spaces. It describes the pullbacks along dependent projections used for the fixed-boundary comparisons.
- **Higher inductive types.** The paper extends the syntax comparison to selected constructors and their computation rules. It develops relative free models and compares their mapping spaces under the stated hypotheses.
- **Cubical calculus.** The specified comparison preserves face restrictions, Kan composition, Glue, and the cubical circle. Normalization results concern the indicated certified relations. Counterexamples identify limits of the original directed rules.

## Build the PDFs

Use **Typst 0.15.1**. A fresh build downloads the pinned `clean-math-paper` template and its dependencies. The Chinese and Japanese editions use Songti SC and Hiragino Mincho ProN by default. Set `FONT_ZH` and `FONT_JA` to select other installed serif fonts.

```sh
./scripts/build-paper.sh
```

The script writes the four PDFs to `output/pdf/`. Set `TYPST` to use a specific compiler path. [paper/main.typ](paper/main.typ) is the shared entry point. Its `lang` input selects `en`, `zh`, `ja`, or `eo`.

The final manuscript date is fixed to December 21, 2026 in the shared layout. [Paper layout](paper/layout.typ)

GitHub Actions builds the editions on pushes to `main`. A successful build of a `v*` tag publishes all four PDFs to its release. [Paper workflow](.github/workflows/paper.yml)

## Lean code

The Lean source is organized by mathematical topic. The module guide lists entry points and gives commands for checking modules with Lean 4.36.0. [Lean module guide](formalization/README.md)

## Citation and licenses

Cite the English edition of the version you consulted. [Citation metadata](CITATION.cff)

The original manuscript text and mathematical content are dedicated under CC0 1.0 Universal. The Typst implementation, Lean code, scripts, and workflows use the MIT license. [CC0 1.0 Universal](LICENSE-CC0) · [MIT](LICENSE)
