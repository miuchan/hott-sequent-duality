#import "../../math/notation.typ": Id

= 引言 <introduction>

设 $Gamma, x:A tack.r d:B$，并给定 $Gamma tack.r u:A$。在依赖项语法中，把 $u$ 代入 $x$ 得到类型为 $B[u \/ x]$ 的项。在相继式演算中，同一步骤写成显式切。如果 $d$ 的最后一步左规则以 $x$ 为主假设，就可以先描述该规则如何消去假设，再说明如何切入它的证明。本文要确定哪些局部等式使这种分工与依赖项的判断等式一致。

Murfet 和 Troiani 在蕴涵片段中建立了固定前提下、模证明变换的相继式证明与简单类型项之间的 Gentzen–Mints–Zucker（GMZ）同构。本文从这一商层面的比较出发。结构部分与 Kaposi 和 Xie 对单次替换和同时替换的比较相关。#cite(<gmz>) @kaposi-xie

符号 $≡$ 表示项语法的判断等式，$∼$ 表示由相继式局部转换生成的同余。上下文、替换、类型和项先按这些等式取商，再在外部集合论中比较。内部的路径 $p:Id_(A)(a,b)$ 本身是一个项。翻译保持其类型及形成、消去规则。局部化所用的同伦也由这些内部路径给出。@hott-book

@simple-types 说明简单类型中切的作用并找回原 GMZ 比较。@dependent-calculus 给出依赖规则和互逆翻译。两侧都构成带族范畴（CwF），其中类型和项可沿替换再索引，上下文扩张表示一条替换及其再索引类型中的一个项。严格同构保持这些选定的运算。@homotopy-localization 以内部等同性的派生截面描述固定边界的各阶路径空间。@higher-inductive-types 讨论指定的高阶归纳型，@cubical-calculus 在独立的立方签名中检验计算与单价运输。
