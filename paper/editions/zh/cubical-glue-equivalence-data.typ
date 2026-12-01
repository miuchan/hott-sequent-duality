#import "../../math/notation.typ": Equiv, Glue, Path, base, glue, hcomp, kan
#let Fib = math.op("Fib")

== Glue 计算中的等价见证 <cubical-glue-equivalence-data>

@cubical-structural-conversion 的 Glue 展示比较包含部分等价的纤维中心与收缩路径。这两类数据都可能改变计算所得的构造子记录。在完整 CCHM 签名中，使用 @cubical-open-circle-records 的空侧面圆周运算 $H(x)=hcomp^(i)[]x$ 与连接填充 $F_x:Path_(S^1)(x,H(x))$。

=== 改变纤维中心

对 $S^1$ 上正向恒等映射，CCHM 第 5.3 节在 $y$ 处取纤维 $Fib_y=Sigma_(x:S^1) Path_(S^1)(y,x)$。通常的中心为 $c_0(y)=(y,upright("refl")_y)$，从该中心到 $(x,p)$ 的收缩为
$
  K_y(x,p)(s)=(p(s), t mapsto p(s and t)).
$
另一个中心为 $c_1(y)=(H(y),F_y)$。从 $c_1(y)$ 到任意一对的收缩，先取 $K_y(c_1(y))$ 的逆，再与通常的收缩连接。连接使用带端点侧面的复合，因而两端点都是严格的。这样得到两个正向映射均为恒等的 $e_0,e_1:Equiv(S^1,S^1)$。

*命题。* Glue 线 $D_j(i)=Glue[(i=1) mapsto (S^1,e_j)]S^1$ 从同一个下端底 $glue[bot mapsto base]base$ 得到不同的空侧面复合，分别为 $H^2(base)$ 与 $H^3(base)$。

*证明。* 在 $i=0$ 两份部分等价数据都处于空面，局部性给出共同的底类型。对底解除粘合，结果为 $base$。因此 CCHM 第 6.2 节与附录 A 的底复合为 $y=H(base)$。一致内面 $forall i . (i=1)$ 与外部侧面均为空。由 CCHM 引理 7，纤维对的延拓就是在常值族 $Fib_y$ 中从中心 $c_j(y)$ 作空侧面复合。该依赖和复合的第一投影为从中心第一投影出发的圆周复合，即 $j=0$ 时为 $H(y)$，$j=1$ 时为 $H(H(y))$。上端 Glue 面全满，所以最终的引入返回这个投影。@cubical-ground-constructors 的基类型圆周记录在完整签名中区分两项。 $square$ @cchm

=== 固定中心，改变收缩路径

保持正向映射与中心 $c_0$。记第一条对 $Fib_y$ 中元素 $b$ 的收缩为 $h_y(b)(s)=K_y(b)(s)$。第二条收缩取路径
$
  h'_y(b)(s)=kan^(k) Fib_y[(s=0) or (s=1) mapsto h_y(b)(s)]h_y(b)(s),
$
其中侧面关于 $k$ 为常值。在 $s$ 的两个端点，侧面全满，所以两条收缩的端点严格相同。记所得等价为 $e,e'$。

*命题。* 在外部维度 $u$ 中，取使用这两个等价的 Glue 线，面为 $(u=0) or (i=1)$，底类型与部分类型都是 $S^1$，外侧面为空，底为 $glue[(u=0) mapsto base]base$。两个顶端项具有不同的圆周记录。

*证明。* 底复合仍为 $y=H(base)$，一致内面为 $(u=0)$。在该面上，部分复合为 $y$。CCHM 引理 6 在该处给出的保持路径为
$
  omega(s)=hcomp^(i)[(s=1) mapsto F_(base)(i)]base.
$
它的下端为 $H(base)=y$，上端为 $F_(base)(1)=y$。因此 $(u=0)$ 上规定的纤维对是 $b=(y,omega)$。从共同中心作延拓，在该面分别使用 $h_y(b)$ 或 $h'_y(b)$。$h_y(b)(s)$ 的第一投影为 $omega(s)$，而由依赖和复合的第一投影规则，$h'_y(b)(s)$ 的第一投影是
$
  hcomp^(k)[(s=0) or (s=1) mapsto omega(s)]omega(s).
$
上端 Glue 面全满，所以结果为延拓对的第一投影。这是以 $y$ 为底、$(u=0)$ 为外侧面的圆周盒，侧面分别如上。侧面语境的泛型维度 $s$ 上，两条侧面记录的根面 $(s=1)$ 与 $(s=0) or (s=1)$ 都是非全满的，且互不相同。在泛型 $u$ 上，$(u=0)$ 是非全满面，因此外层盒保留其侧面记录。自由圆周记录的区分给出结论。 $square$ @cchm

这两个例子检验了仅保留类型、面与正向映射时会丢失的数据。@cubical-structural-conversion 的严格比较和复合使用上述计算所需的中心与收缩字段。
