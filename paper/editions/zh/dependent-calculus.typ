#import "../../shared/notation.typ": *
#import "../../shared/formulas.typ": cwfResult, headTranslations, headRoundtrip

= 依赖相继式演算与 HoTT <dependent-calculus>

== 显式替换的结构方程

在项语法中，$sigma:Delta arrow Gamma$ 是按目标依赖望远镜排列的同时替换元组。相继式用空上下文、恒等、复合、投影 $pi_(A)$、末变量 $q_(A)$、截面 $s_(u)$ 和提升 $rho^(+A)$。作用 $X[rho]$ 是显式节点。除范畴律、空映射唯一性与再索引函子律外，规定
$ pi_(A) s_(u)&∼Idmap, & q_(A)[s_(u)]&∼u, \
  pi_(A) rho^(+A)&∼rho pi_(A[rho]), & q_(A)[rho^(+A)]&∼q_(A[rho]), \
  tau&∼(pi_(A) tau)^(+A) s_(q_(A)[tau]). $
这里 $tau$ 的目标是 $Gamma . A$，复合从右向左。令 $⟨rho,u⟩=rho^(+A)s_(u)$，于是任意箭头由投影及末变量唯一配出，且
$ s_(u) rho ∼ rho^(+A) s_(u[rho]). $
对目标长度归纳，每个结构推导都是投影、截面及其提升的复合。依赖后缀沿提升再索引。交换由良类型重命名给出，收缩由重复同一个良类型分量给出。原始依赖族也可作为参数，例如 $x:O tack.r B(x)$，只给出形成规则及 $B(a)[rho]∼B(a[rho])$，因此在无宇宙的 $Pi$ 片段也能检验依赖性。@kaposi-xie

== 依赖类型的左规则

对消去数据 $D$，令主公式为 $P_(D)$，在 $Gamma . P_(D)$ 上的后件为 $R_(D)$。相继式引入 $H_(D):R_(D)$，一般消去是 $E_(D)(u)=H_(D)[s_(u)]$。结构交换为
$ H_(D)[rho^(+P_(D))]∼H_(D[rho]). $
对一个依赖延续 $k$，局部展开为 $k[s_(H_(D))]$。形成和右规则逐参数与基本结构步交换，绑定参数使用相应提升。结构分解把这些规则推广到一般替换。

- *依赖积。* $P=Pi(A,B)$，数据含 $a:A$，后件为 $B[⟨pi,a[pi]⟩]$。切入抽象得到 $b[s_(a)]$。另给函数 $eta$，即 $lambda E(f[pi],q)∼f$。
- *依赖和。* $P=Sigma(A,B)$，动机 $C$ 在 $Gamma . P$ 上，分支 $d$ 在 $Gamma,x:A,y:B(x)$ 上，类型取 $C$ 沿配对 $m=(pi pi,pair(x,y))$ 的实例。后件为 $C$。切入 $pair(a,b)$ 得 $d[⟨Idmap,a,b⟩]$。
- *等同性。* $P=Id_(A)(a,b)$，动机 $C$ 位于 $Theta=(Gamma,x:A,y:A,e:Id_(A)(x,y))$，对角分支 $d:C[r]$ 位于 $Gamma . A$，其中 $r=(pi,q,q,refl_(q))$。左规则后件为 $C[delta]$，其中 $delta=(pi,a[pi],b[pi],q)$。反身主切为 $H_(D)[s_(refl_(a))]∼d[s_(a)]$，其类型用 $delta s_(refl_(a))∼r s_(a)$ 对齐。

对 $Sigma$ 和 $Id$ 的交换，逐分量比较提升与 $m,r,delta$ 的两个复合。两边的旧分量由投影方程给出，新增分量由配对、反身引入和末变量的交换给出，故在对应的动机和分支上得到同一个再索引。这验证了各主切和左规则交换的依赖类型。

== 宇宙、单价与双向翻译

在上述签名上加一个 Tarski 宇宙 $cal(U)$、解码 $El$ 及三种代码，满足 $El(hat(Pi)(u,v))≡Pi(El(u),El(v))$ 和 $Sigma,Id$ 的对应解码规则。等价 $Equiv(X,Y)$ 由函数 $f$ 与其纤维 $Sigma_(x:X) Id_(Y)(f(x),y)$ 逐点可缩的证明组成。用 $J$ 定义 $idtoequiv_(u,v):Id_(cal(U))(u,v) arrow Equiv(El(u),El(v))$，对角取恒等等价。恒等纤维以 $(y,refl_(y))$ 为中心，收缩由 $J$ 处理配对再用 $Sigma$ 消去。加入闭项
$ upright("ua"):
  Pi_(u,v:cal(U)) isEquiv(upright("idtoequiv")_(u,v)). $
相继式先用既有规则形成该类型，再加入指定项；其使用经终态射弱化。宇宙构造、解码及该项都由两边同名解释。@hott-book

#cwfResult

*证明。* $F$ 读取结构分量并执行同时替换。$G$ 逐声明配出替换，变量从投影与末变量得到。设 $E^(T)$ 是项语法的消去，两个解释在消去处为
#headTranslations
前向执行截面替换后，基底投影变成恒等，主变量变成 $F(u)$。反向的再索引引理先由 $s_(u)rho∼rho^+s_(u[rho])$ 和左规则交换得到 $E_(D)(u)[rho]∼E_(D[rho])(u[rho])$。再对构造和绑定归纳，$G(X[sigma])∼G(X)[G(sigma)]$。因此两边逐条传递计算等式。右规则与解码保持，三个主切分别读作 $Pi,Sigma,J$ 的 $beta$，函数展开读作 $eta$。类型和索引由形成与再索引保持。$F G$ 对项恢复原构造，对结构箭头恢复元组。另一个往返在裸左规则头上给出
#headRoundtrip
最后一步由投影和末变量确定。延续先按局部展开，其他形成和再索引按参数归纳。由两个严格往返，$F$ 也反映等式。该证明先独立用于依赖 $Pi$，再加 $Sigma$ 和 $Id$，最后加入宇宙与单价闭项。这三步分别只用当步已有的规则。$square$

严格保持 $Id$、$J$ 和再索引，意味着 $Id_(Id_(A)(a,b))(p,q)$ 及任意深度的有限迭代由同样的类型和项双射传送。
