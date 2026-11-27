#let hpush = math.op("Push")
#let hleft = math.op("inl")
#let hright = math.op("inr")
#let hglue = math.op("glue")
#let hind = math.op("ind")
#let hid = math.op("Id")
#let htransport = math.op("tr")
#let hapd = math.op("apd")
#let hidmap = math.op("id")

== 参数化同伦推出 <hit-pushout>

推出规则适用于任意参数上下文中的张成。取 $S,A,B$ 为 $Gamma$ 上的类型，取 $f:A[pi_(S)]$ 和 $g:B[pi_(S)]$ 为 $Gamma . S$ 上的项。记 $overline(f)=⟨pi_(S),f⟩$ 与 $overline(g)=⟨pi_(S),g⟩$ 为到 $Gamma . A$、$Gamma . B$ 的替换。张成参数记为 $L=(S,A,B,f,g)$。在 $Gamma$ 形成 $P=hpush(L)$。引入规则在 $Gamma$ 中给出
$
  hleft_(L)(a)&: P && quad (a:A), \
  hright_(L)(b)&: P && quad (b:B), \
  hglue_(L)(c)&: hid_(P)(hleft_(L)(f[s_(c)]), hright_(L)(g[s_(c)])) && quad (c:S).
$
这是 HoTT Book §6.8 的点与路径构造，允许整个张成随外部上下文变化。@hott-book

记 $i_(A):Gamma . A arrow Gamma . P$ 与 $i_(B):Gamma . B arrow Gamma . P$ 为分别保留基底、末分量取 $hleft_(L[pi_(A)])(q_(A))$ 与 $hright_(L[pi_(B)])(q_(B))$ 的替换。取 $l=i_(A) ∘ overline(f)$、$r=i_(B) ∘ overline(g)$，并在 $Gamma . S$ 记 $gamma=hglue_(L[pi_(S)])(q_(S))$。于是 $gamma$ 的端点是 $l,r$ 的末分量。给定动机 $M$ 于 $Gamma . P$，令分支数据为
$
  Gamma . A &⊢ d_(A):M[i_(A)], \
  Gamma . B &⊢ d_(B):M[i_(B)], \
  Gamma . S &⊢ d_(S):Q, quad
  Q = hid_(M[r])(htransport_(M)(gamma,d_(A)[overline(f)]),d_(B)[overline(g)]).
$
这里 $D=(L,M,d_(A),d_(B),d_(S))$。运输 $htransport_(M)$ 是固定基底 $Gamma$ 时由 $J$ 定义的运输。上式的结果类型 $M[r]$ 与 $d_(B)[overline(g)]$ 的类型由替换的复合律对齐。

依赖 $lambda$ 一侧的消去为 $hind_(D)(u):M[s_(u)]$，其中 $u:P$ 于 $Gamma$。判断性点计算为
$
  hind_(D)(hleft_(L)(a)) &equiv d_(A)[s_(a)], \
  hind_(D)(hright_(L)(b)) &equiv d_(B)[s_(b)].
$
在 $Gamma . P$ 记通用截面为 $k_(D)=hind_(D[pi_(P)])(q_(P))$，其中参数沿 $pi_(P)$ 作带绑定的弱化。该截面的类型由 $pi_(P)^(+P) ∘ s_(q_(P))=hidmap_(Gamma . P)$ 对齐为 $M$。在 $Gamma . S$ 有命题性路径计算项
$
  beta_(hglue)(D) : hid_(Q)(hapd_(M)(k_(D),gamma),d_(S)).
$ <pushout-glue-beta>
依赖作用 $hapd_(M)$ 由 $J$ 定义，对角分支取截面的反身路径。因两条点计算，$k_(D)[l]$ 与 $k_(D)[r]$ 分别判断等于 $d_(A)[overline(f)]$ 与 $d_(B)[overline(g)]$，故 $hapd_(M)(k_(D),gamma)$ 的类型可转换成 $Q$。对 $beta_(hglue)(D)$ 用 $s_(c)$ 再索引即可得到任意 $c:S$ 处的计算见证。

在相继式一侧采用相同的形成和引入前提，显式写出其中的替换。左规则在主假设扩张中给出 $Gamma . P ⊢ H_(D):M$，并以 $E_(D)(u)=H_(D)[s_(u)]$ 表示任意主证明的消去。两条主切为
$
  H_(D)[s_(hleft_(L)(a))] &∼ d_(A)[s_(a)], \
  H_(D)[s_(hright_(L)(b))] &∼ d_(B)[s_(b)].
$
再取路径计算项 $beta_(hglue)^(sans(S))(D)$，其类型为 @pushout-glue-beta 中将 $k_(D)$ 换为 $H_(D)$ 所得的等同性。为核对其端点类型，沿 $i_(A)$ 再索引 $H_(D)$ 并分解 $i_(A)=pi_(A)^(+P) ∘ s_(hleft_(L[pi_(A)])(q_(A)))$。先交换提升与左规则，再应用左点主切，结果是 $d_(A)[pi_(A)^(+A)][s_(q_(A))] ∼ d_(A)$。沿 $i_(B)$ 的计算同理。再分别沿 $overline(f),overline(g)$ 再索引，即得所需的两个端点判断等式。这样先有形成、引入、左规则及点主切，路径计算项的类型才使用这些等式。

对基本结构步 $rho:Delta arrow Gamma$，新形成与三个引入规则按 @hit-transfer 的通式与切交换。张成中的 $f,g$ 沿 $rho^(+S)$ 再索引，动机 $M$ 沿 $rho^(+P)$，三个分支分别沿 $rho^(+A),rho^(+B),rho^(+S)$ 再索引。左规则与路径计算项的交换式分别为
$
  H_(D)[rho^(+P)] &∼ H_(D[rho]), \
  beta_(hglue)^(sans(S))(D)[rho^(+S)] &∼ beta_(hglue)^(sans(S))(D[rho]).
$
这些式子的对型来自上下文扩张的配对律、形成及引入的交换式，以及由 $J$ 派生的运输和依赖作用的再索引律。例如 $f[s_(c)][rho] ∼ f[rho^(+S)][s_(c[rho])]$ 使再索引后的胶合路径具有所需的第一个端点，第二个端点用 $g$ 作同一计算。以撇号表示再索引后重新构造的替换，逐分量有
$
  rho^(+P) ∘ i'_(A) &∼ i_(A) ∘ rho^(+A), \
  rho^(+A) ∘ overline(f)' &∼ overline(f) ∘ rho^(+S).
$
$B,g$ 一侧的两式同理。因此两个端点和分支类型同时再索引。路径计算项的类型还用左规则交换式对齐其依赖作用。由基本结构步的分解，上述等式推广到任意再索引。于是 @hit-transfer 的逆向翻译恢复 $H_(D)$ 并将命题性计算见证逐个译回，两套扩张语法构成保留推出规则的严格 CwF 同构。

$S,A,B$ 与动机均可取外部类型。本节的 $hpush(L)$ 是该层的类型形成规则，宇宙与单价性沿用 @tarski-univalence 的指定结构。此处的命题性计算项比较路径证明，局部主切负责两类点构造的判断性计算。
