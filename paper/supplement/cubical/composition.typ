#let kc = math.op("comp")
#let kfill = math.op("fill")
#let ktr = math.op("transp")
#let kpath = math.op("Path")
#let kglue = math.op("Glue")
#let kgintro = math.op("glue")
#let kgout = math.op("unglue")
#let kcontr = math.op("contr")
#let kpres = math.op("pres")
#let kfib = math.op("extendFib")
#let kline = math.op("lineEquiv")
#let keq = math.op("Equiv")
#let kiscontr = math.op("isContr")
#let kiseq = math.op("isEquiv")
#let kua = math.op("eqToPath")
#let ksucc = math.op("s")

== Kan 组合与计算型单价 <cubical-kan>

记 $A(r)=A[i ↦ r]$，反向族记作 $A^(-)=A[i ↦ 1-i]$。方括号内 $phi ↦ u$ 指定义在限制上下文里的部分项。给定 $Gamma ⊢ phi:bb(F)$、$Gamma,i:bb(I) ⊢ A$、$Gamma,phi,i:bb(I) ⊢ u:A$，以及 $Gamma ⊢ a_(0):A(0)$ 且 $a_(0) equiv u(0)$ 于 $Gamma,phi$，组合在 $Gamma$ 中给出
$
  kc^(i) A [phi ↦ u] a_(0) : A(1),
  quad kc^(i) A [phi ↦ u] a_(0) equiv u(1) quad "于" Gamma,phi.
$
当 $phi equiv 1_(bb(F))$ 时，边界等式在整个 $Gamma$ 成立。沿替换 $rho:Delta arrow Gamma$，记 $rho^(+i)$ 为把绑定的 $i$ 送到新维度 $j$ 的提升。交换式为
$
  (kc^(i) A [phi ↦ u] a_(0))[rho]
    equiv kc^(j) (A[rho^(+i)]) [phi[rho] ↦ u[rho^(+i)]] (a_(0)[rho]).
$
绑定维度经改名后，该式同时作用在族、部分项及初值上。下文多个面标记组成的括号表示这些面之并上的系统，重叠处均须判断相等。空括号为在 $0_(bb(F))$ 上的空系统。

在 $Gamma,i:bb(I)$ 中定义填充，在 $Gamma$ 中定义运输
$
  kfill^(i) A [phi ↦ u] a_(0)
    &:= kc^(j) (A[i ↦ i ∧ j]) [phi ↦ u[i ↦ i ∧ j], (i=0) ↦ a_(0)] a_(0), \
  ktr^(i) A a_(0) &:= kc^(i) A [] a_(0) .
$
其中 $j$ 新鲜。填充在 $i=0$ 的值为 $a_(0)$，由全侧面计算得到。令 $i=1$ 时，$1 ∧ j=j$，并由系统局部性删除空面分支，得到原组合。在 $phi$ 上，填充由组合的边界等式与 $u$ 一致。以下采用 CCHM §4.3–§4.6 的计算规则。@cchm

*依赖积。* 设 $C=Pi_(x:A) B$，部分项为 $mu$，初值为 $f_(0)$。给定 $a_(1):A(1)$，令 $v=(kfill^(i) A^(-) [] a_(1))[i ↦ 1-i]$，于是 $v(1) equiv a_(1)$。应用的计算为
$
  (kc^(i) C [phi ↦ mu] f_(0))(a_(1))
    equiv kc^(i) (B[x ↦ v]) [phi ↦ mu(v)] (f_(0)(v(0))).
$
相继式中，左侧的应用读作以该组合项为主证明的派生消去。

*依赖和。* 设 $C=Sigma_(x:A) B$，部分项为 $w$，初值为 $w_(0)$。记 $w.1,w.2$ 为第一与第二投影，令 $a=kfill^(i) A[phi ↦ w.1]w_(0).1$。则
$
  c_(1) &:= kc^(i) A[phi ↦ w.1]w_(0).1, \
  c_(2) &:= kc^(i) (B[x ↦ a])[phi ↦ w.2]w_(0).2, \
  kc^(i) C [phi ↦ w] w_(0) &equiv (c_(1),c_(2)).
$
右侧第二项的类型以 $a(1) equiv kc^(i) A[phi ↦ w.1] w_(0).1$ 对齐。依赖和使用两个投影在配对上的判断性计算及 $(w.1,w.2) equiv w$。相继式中的投影同样读作派生消去。

*自然数。* 组合对同一构造子形状的初值和部分数据有两条规则
$
  kc^(i) bb(N) [phi ↦ 0] 0 &equiv 0, \
  kc^(i) bb(N) [phi ↦ ksucc(n)] ksucc(n_(0))
    &equiv ksucc(kc^(i) bb(N) [phi ↦ n] n_(0)).
$
第二式以 $n_(0)$ 在 $phi$ 上匹配 $n(0)$ 为前提。

*依赖路径。* 设 $C=kpath^(j) A u v$，其中被绑定的路径维度 $j$ 与组合维度 $i$ 不同。$p:C$ 是部分路径，$p_(0):C(0)$ 是初值。取新鲜的路径维度代表 $j$，规定
$
  kc^(i) C [phi ↦ p] p_(0)
    equiv ⟨j⟩ kc^(i) A [phi ↦ p(j), (j=0) ↦ u, (j=1) ↦ v] (p_(0)(j)).
$
右侧在 $j=0,1$ 的值由组合的边界规则给出。$p_(0)(j)$ 的 $i=0$ 类型及其与三个侧面的匹配来自路径端点和初值前提。此式把 §4.5 的路径计算用于 §9.2 的依赖路径族。@cchm

*胶合类型。* 记 $D=kglue[phi ↦ (T,f)] A$，其中 $T$ 和 $f:keq(T,A)$ 在 $phi$ 上给出，$f$ 用于应用时指其底层函数。$D$ 在 $phi$ 上判断等于 $T$。$kgout(b)$ 在 $phi$ 上等于 $f(b)$，而 $kgintro[phi ↦ t]a$ 以 $a:A$ 在 $phi$ 上等于 $f(t)$ 为前提。胶合和去胶合满足
$
  kgout(kgintro[phi ↦ t]a) &equiv a, \
  kgintro[phi ↦ b](kgout(b)) &equiv b, \
  kgintro[1_(bb(F)) ↦ t](f(t)) &equiv t .
$
在相继式语法中，去胶合使用其左规则和一次切。以下辅助项固定为 CCHM §5–§7.1 的表达式。记 $kiscontr(X)=Sigma_(c:X) Pi_(z:X) kpath X c z$、$kiseq(f)=Pi_(y:A) kiscontr(Sigma_(x:T) kpath A y (f(x)))$，并取 $keq(T,A)=Sigma_(f:T arrow A) kiseq(f)$。若 $p:kiscontr(X)$，则
$
  kcontr(p)[phi ↦ u] := kc^(i) X[phi ↦ p.2(u)(i)]p.1 .
$
对 $f:keq(T,A)$ 与 $y:A$，$kfib(f)[phi ↦ (t,alpha)]y$ 定义为 $kcontr(f.2(y))[phi ↦ (t,alpha)]$，其类型是 $Sigma_(x:T) kpath A y (f(x))$，且在 $phi$ 上取指定数据。对随 $i$ 变化的 $f:T arrow A$、部分 $t:T$ 及匹配的 $t_(0):T(0)$，令 $v=kfill^(i) T[psi ↦ t]t_(0)$，取新鲜 $j$，定义
$
  kpres^(i) f[psi ↦ t]t_(0)
    := ⟨j⟩ kc^(i) A [psi ∨ (j=1) ↦ f(v)] (f(0)(t_(0))).
$
它从 $kc^(i) A[psi ↦ f(t)](f(0)(t_(0)))$ 连到 $f(1)(kc^(i) T[psi ↦ t]t_(0))$，在 $psi$ 上为常路径。

对 $D$ 随 $i$ 变化时的组合，设部分项 $b:D$ 定义在 $Gamma,psi,i$，初值为 $b_(0):D(0)$。写 $a=kgout(b)$、$a_(0)=kgout(b_(0))$、$delta=forall i.phi$，令
$
  a_(1)' &= kc^(i) A[psi ↦ a]a_(0), \
  t_(1)' &= kc^(i) T[psi ↦ b]b_(0)
    && quad "于" Gamma,delta, \
  omega &= kpres^(i) f[psi ↦ b]b_(0)
    && quad "于" Gamma,delta.
$
在 $Gamma,phi(1)$ 中用 $kfib(f(1))$ 填充以 $a_(1)'$ 为基点的纤维，取部分数据
$
  (t_(1),alpha) :=
    kfib(f(1))[delta ↦ (t_(1)',omega), psi ↦ (b(1),⟨j⟩a_(1)')] a_(1)'.
$
其中 $j$ 新鲜。在 $delta ∧ psi$ 上，$t_(1)' equiv b(1)$ 且 $omega$ 是常路径，故该系统相容。最后规定
$
  a_(1) &:= kc^(j) (A(1)) [phi(1) ↦ alpha(j), psi ↦ a(1)] a_(1)', \
  kc^(i) D[psi ↦ b]b_(0) &equiv kgintro[phi(1) ↦ t_(1)]a_(1) .
$
这里 $alpha(0) equiv a_(1)'$、$alpha(1) equiv f(1)(t_(1))$，且 $alpha$ 在 $psi$ 上为常路径。因此 $a_(1)$ 具有胶合引入要求的边界，并在 $psi$ 上还原 $a(1)$。在该侧面上，$t_(1) equiv b(1)$ 于 $phi(1)$，再由胶合的展开式得到 $kgintro[phi(1) ↦ t_(1)]a_(1) equiv b(1)$。若 $phi$ 在整个 $Gamma,i:bb(I)$ 为全面，则 $delta$ 为全面、$t_(1) equiv t_(1)'$，组合右侧依全侧面胶合式等于 $t_(1)'$，所以与 $T$ 上的组合对齐。这给出 §6.2 与附录 A 的组合式。@cchm

*宇宙。* 取 CCHM 的 Russell 宇宙 $cal(U)$。为给出组合右侧的确切项，先定义族 $E$ 的正向等价 $kline^(i) E:keq(E(0),E(1))$。其底层函数为 $f(x)=ktr^(i) E x$，取反向函数 $g(y)=ktr^(i) E^(-) y$ 及填充
$
  u_(x)=kfill^(i) E [] x,
  quad
  v_(y)=(kfill^(i) E^(-) [] y)[i ↦ 1-i].
$
对于 $y:E(1)$，在额外维度 $j$ 中记
$
  theta_(0) := kfill^(i) E[(j=0) ↦ v_(y),(j=1) ↦ u_(g(y))] g(y).
$
纤维中心是 $z_(y)=(g(y),⟨j⟩theta_(0)[i ↦ 1])$。给定纤维项的投影 $x,beta$，令
$
  theta_(1) &:=
    (kfill^(i) E^(-) [(j=0) ↦ v_(y)[i ↦ 1-i],(j=1) ↦ u_(x)[i ↦ 1-i]] (beta(j)))[i ↦ 1-i], \
  w &:= theta_(1)[i ↦ 0].
$
在再添的新鲜维度 $k$ 中，取
$
  Xi &:= [(k=0) ↦ theta_(0),(k=1) ↦ theta_(1),
          (j=0) ↦ v_(y),(j=1) ↦ u_(w[j ↦ k])], \
  d &:= kc^(i) E Xi (w[j ↦ j ∧ k]).
$
记收缩路径为 $h_(y)(x,beta)=⟨k⟩(w[j ↦ k],⟨j⟩d)$。在 $j=0,1$，$d$ 的值为 $y$ 与 $f(w[j ↦ k])$。在 $k=0,1$，侧面分别给出中心和 $(x,beta)$。定义
$
  kline^(i) E := (f, lambda y. (z_(y), lambda z. h_(y)(z.1,z.2))).
$
这样固定了 §7.1 的等价数据。若 $E:cal(U)$ 定义在 $Gamma,phi,i$ 且 $A_(0):cal(U)$ 在 $phi$ 上与 $E(0)$ 一致，则规定
$
  kc^(i) cal(U)[phi ↦ E]A_(0)
    equiv kglue[phi ↦ (E(1),kline^(i) E^(-))] A_(0).
$
此处等价方向是从部分终端类型 $E(1)$ 到部分初值 $E(0)$，后者沿 $phi$ 与 $A_(0)$ 对齐。@cchm

圆周的组合及其消去计算见 @cubical-circle。

*单价项。* 附录 B 的等价到宇宙路径的项为
$
  kua(f) :=
    ⟨i⟩ kglue[(i=0) ↦ (A,f), (i=1) ↦ (B,kline^(k) B)] B .
$
这里 $f:keq(A,B)$，$kua(f):kpath cal(U) A B$，$kline^(k) B$ 使用常族 $B$。两个端点由胶合的全侧面等式判断得到。反向从 $p:kpath cal(U) A B$ 取 $kline^(i) (p(i))$。附录 B 引理 25 给出两向的路径见证，并在推论 26 得到单价性。特别地，比较运输和原等价的见证居于
$
  kpath (A arrow B) (lambda x. ktr^(i) (kua(f)(i)) x) f.1 .
$
本演算将该见证作为由已有规则定义的项。展开运输会留下常族上的运输，从填充得到其与恒等的路径。判断等式使用上列组合和 Glue 方程。@cchm

本节的辅助符号均按所示表达式展开。翻译这些表达式时逐个解释维度抽象、部分系统和组合，应用、投影和去胶合在相继式一侧展开为左规则加切。于是新的组合计算式在相继式一侧用相同参数和局部节点写出，且无需引入独立的单价公理。
