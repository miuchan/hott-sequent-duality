#import "../../math/notation.typ": *
#import "../../math/formulas.typ": nestedPolynomialFormula, sphereTower

= 高次帰納型への拡張 <higher-inductive-types>

== シグネチャから帰納規則を生成する <hit-signature-rules>

Kaposi と Kovács の高次帰納–帰納シグネチャを入力とする。シグネチャ $Xi$ は外部パラメータ文脈 $Gamma$ 上の有限テレスコープであり、各宣言は先行宣言に依存できる。コードの宇宙、復号された小さい型を定義域に持つ積、小さい型での同一視、コード間の同一視、外部型で添字付けられた積を用いる。積の定義域の制約で厳密正性を確保する。相互に添字付けられる型族、任意の有限次元の境界、無限分岐を同じ文法で扱える。シグネチャの二種類の $J$ では反身計算は命題的である。@kaposi-kovacs-hiits

比較は @eq-cwf と同様の厳密同型を備えたホスト構文に相対的である。文法全体の翻訳には適切な宇宙階層、単位型、判断的 $beta,eta$ を備えた $Pi,Sigma$、および判断的反身計算を備えた $Id,J$ を用いる。シグネチャの命題的反身計算は表示代数と切断でも項のままである。例えば Tarski 宇宙を階層化し、各宇宙の次の階層でのコード、積・和・同一視・単位型のコード、復号を保つコード持ち上げを加える。持ち上げは恒等、合成、コード構成と可換にする。対応する右規則に実参の交換を与える。単位型の消去は末尾の仮定への左規則とその主切で比較し、和の $eta$ は標準仮定での $pair(fst(q),snd(q))∼q$ を切断に沿って再添字付けする。これらの通常の規則も @dependent-calculus の帰納によって厳密に比較できる。

シグネチャの代数 $cal(A)(Xi)$、表示代数 $cal(D)(Xi,a)$、切断 $cal(S)(Xi,a,d)$ は宣言に関する再帰で計算する。各段で以前のレコードに依存するフィールドを一つ加える。すべてのフィールドを順に射影して組み直すと、和の $beta,eta$ によりレコードとテレスコープを行き来できる。単位型の $eta$ を仮定しない場合は空接頭部の単位成分も保持する。@kaposi-kovacs-hiits

1. 代数のフィールドを順に構成子 $a^*$ として宣言する。途中で既に宣言したフィールドを後続の型へ代入する。型族のコードを復号して型を得る。
2. 表示代数 $cal(D)(Xi,a^*)$ のフィールドを動機と分岐 $d$ にする。同一視でのフィールドは始点側の値を移送したものと終点側の値を比較する。反復して高次の境界を得る。
3. $cal(S)(Xi,a^*,d)$ の各フィールドを切断演算にする。型族宣言では積に従って添字を先に処理し、宇宙の場合から型族の要素に対する消去関数を得る。点および経路の宣言は命題的計算の見証を与える。型は先行フィールドを含み、必要な移送を保つ。

代数準同型 $cal(M)(Xi,a^*,a)$ のフィールドからは同じ手順で再帰規則を生成できる。型族のフィールドは目標代数への写像を与え、残りのフィールドは構成子の保存を見証する。帰納規則で再帰を定義する場合は定義をそのまま翻訳する。例えば平行経路 $p,q:x=y$ の上の $theta:Id_(Id_(A)(x,y))(p,q)$ に対し、$L(r)=DPath_(C)(r;d_x,d_y)$ と置けば、表示される二次の分岐は $Id_(L(q))(tr_(L)(theta,d_p),d_q)$ の項である。切断の計算の型には、その前に与えた点および経路の計算も入る。@kaposi-kovacs-hiits

== 局所規則と一様な拡張定理 <hit-signature-metatheorem>

各消去関数の最後の引数を主項とする。残りの添字・動機・分岐を $D$ と書き、主型を $P_D$、$Gamma . P_D$ 上の結果族を $R_D$ とする。項の規則 $e_D(u):R_D[s_(u)]$ に対し、シークエントでは末尾の主仮定に対する $H_D:R_D$ を加え、$E_D(u)=H_D[s_(u)]$ とする。関数としての形は抽象と $Pi$-$eta$ で戻る。規則の型に現れる式を再帰的に翻訳する際、変数は射影、構成子と見証は右規則、消去は頭と切断で読む。束縛の下では代入をその束縛まで持ち上げる。右規則の交換は各実参を再添字付けし、左規則の交換は $H_D[rho^(+P_D)]∼H_(D[rho])$ とする。与えられた判断的計算 $e_D(c(v)) equiv b_D(v)$ が両辺とも当該結果族で型付けられるときは、$H_D[s_(c(v))]$ から翻訳した右辺への主切を追加する。見証に対する右規則は端点を結ぶ項を与える。

*定理。* ホスト上の任意のこの良構成なシグネチャについて、生成された二つの構文商は厳密 CwF 同型をなす。構成子、帰納および再帰、命題的計算の見証と、追加した判断的計算を保つ。外部パラメータの再添字付けに可換であり、拡張を繰り返せる。

*証明。* 持ち上げは旧成分と最後の変数で決まるため、束縛テレスコープの各段階で合成と可換になる。変数と組については成分を読み、通常の演算と右規則についてはこの持ち上げに沿う実参の交換を使う。消去は次の計算に従う。
$
  E_D(u)[rho] &∼ H_D[s_(u) rho] \
              &∼ H_D[rho^(+P_D)][s_(u[rho])] \
              &∼ E_(D[rho])(u[rho]).
$
移送と同一視を含む見証の型にも同じ帰納を適用する。$F$ は主仮定上の頭を弱めた消去に、$G$ は消去を頭と切断に送る。先に翻訳したフィールドと上の代入計算を使うと、型付け、型の変換、代入組に関する同時帰納が成り立つ。交換は項の代入、主切は指定した判断的計算に移り、見証は項として移る。逆向きもこれらの生成規則を保つ。往復は変数・組・右規則では実参の帰納から従う。項の消去は切断の成分式で戻る。頭では $H_(D[pi])[s_(q)]∼H_D[pi^(+P_D)][s_(q)]∼H_D$ であり、最後は合成の成分が恒等に一致することによる。この証明は同じ形で直接指定した有型の規則にも適用できるため、以下の例では型を周囲型にし、点計算を判断的に取れる。以上は自由生成された構文の比較であり、あるモデルで消去を持つ代数を構成することは別の問題である。$square$

外部の小さい型 $A$ で枝分かれする木の構成子 $upright("node"):((a:A) arrow T) arrow T$ の方法は、実参 $f:(a:A) arrow T$ と帰納データ $(a:A) arrow C(f(a))$ を取る。点計算を判断的に指定すると、主切は枝の列挙をせずに $lambda a. E_D(f(a))$ を分岐に渡す。

== 依存束縛規則の比較 <hit-binding-rules>

独立に与えられた型付き規則にも頭規則を構成できる。順序付けた実参の先頭部分 $D$ を $Gamma$ に置き、最初に選んだ主実参以降の依存部分全体をテレスコープ $T_(D)$ にまとめる。普通の項はそのままフィールドとする。局所束縛 $Theta$ の下で $b:B$ を要求する場合は $Pi_(Theta) B$ をフィールドとし、抽象で値を与え、適用で元の前提を復元する。二つの操作は $beta eta$ で互いに逆となり、再添字付けと可換である。型を取る後続の実参には元の提示が与えるコードを用いる。判断的等式で実参を制限する場合はその制限の表現も必要であり、規則は一般の組に対して型付けられなければならない。@bauer-haselwarter-lumsdaine

例えば $a:A$、$b:B(a)$、$z:C(a,b)$ の下の方法 $d(z):L(a,b,z)$ を用いる規則では、後続の宣言は $x:A$、$y:B(x)$、$f:Pi_(z:C(x,y)) L(x,y,z)$ となる。実参は $(a,b,lambda z.d(z))$ の切断を与えるので、その対における方法があればよい。$pi_(D):Gamma . T_(D) arrow Gamma$ を射影、$q_(D)$ を一般の組、$s_(u)=⟨Idmap,u⟩$ を切断とする。項規則 $e_(D)(u):R_(D)[s_(u)]$ を $Gamma . T_(D)$ 上の頭 $H_(D):R_(D)$ に置き換え、全テレスコープに沿う交換 $H_(D)[rho^+]∼H_(D[rho])$ を加える。元の等式の条件と両辺に現れる消去は再帰的に頭と切断へ翻訳し、束縛ごとに代入を持ち上げる。命題的計算は翻訳した同一視型の項として保つ。

*命題。* 二つの規則拡張の厳密モデル圏は、共通ホストの分裂 CwF モデル圏上で同型である。頭を $e_(D[pi_(D)])(q_(D))$ と読み、項を $H_(D)[s_(u)]$ として復元する。持ち上げの成分は $rho pi_(D[rho])$ と $q_(D[rho])$ であるから、項の再添字付けが頭の交換を与える。成分の一意性が $rho^+s_(u[rho])=s_(u)rho$ を与えるので逆向きも従う。項の往復には $pi_(D)s_(u)=Idmap$ と $q_(D)[s_(u)]=u$ を、頭の往復には $pi_(D)^+ s_(q_(D))=Idmap$ を用いる。式の帰納で束縛を同じように扱えば、等式の条件と結論も保たれる。厳密射は射影と一般の組と切断を保つので、モデルと射の両方で逆になる。自由モデルを取ると厳密構文同型を得る。これはこの表現を備えた任意の既定の高次帰納規則に適用できる。新たな帰納規則の抽出と特定のモデルでの代数の構成は別の課題である。$square$

== 円周と判断的点計算 <ja-circle>

$C$ を $Gamma . A$ 上の型、$r:Id_(A)(x,y)$、$a:C(x)$、$b:C(y)$ とし、$DPath_(C)(r;a,b)=Id_(C(y))(tr_(C)(r,a),b)$ と書く。切断 $h$ が与える $apd_(h)(r)$ は $DPath_(C)(r;h(x),h(y))$ の項であり、$J$ で反身分岐を取って定める。円周に $base:S^(1)$ と $loop:Id_(S^(1))(base,base)$ を加える。動機 $C$ とデータ $D=(C,b,l)$ は $b:C(base)$ と $l:DPath_(C)(loop;b,b)$ を含む。消去 $ind_(D)(u):C(u)$ の基点計算は判断的に $ind_(D)(base)≡b$ である。標準切断 $h^(T)_(D)=ind_(D[pi])(q)$ の環の計算は次の項である。
$
  beta^(T)_(loop)(D):
    Id_(DPath_(C)(loop;b,b))(apd_(h^(T)_(D))(loop),l).
$
基点計算で左端がこの型へ変換できる。HoTT Book §6.4、A.3.2 と同じ計算の区別であり、ここでは大きな動機も許す。宇宙内の円周にするなら両側に閉コードと対応する復号式を付ける。@hott-book

シークエント側で $Gamma . S^(1) tack.r H_(D):C$ と $H_(D)[s_(base)]∼b$ を加え、環の計算には上の式の $h_(D)^(T)$ を $H_(D)$ に置き換えた項を加える。$H_(D)$ は持ち上げで交換し、環の見証項はパラメータの再添字付けと交換する。$C$ と環の依存作用の交換は $J$ から得る。$F$ は見証項をその同名項に送り、$G$ の側では $E_(D[pi])(q)∼H_(D)$ で型を合わせる。

円周の非依存再帰も確認できる。一定族 $A$ では $J$ により $c(r,a):tr_(A)(r,a)=a$ を作る。$a:A,p:Id_(A)(a,a)$ に対し分岐を $c(loop,a) dot p$ として $h:S^(1) arrow A$ を得る。$J$ で $apd_(h)(r)=c(r,h(x)) dot upright("ap")_(h)(r)$ を証明し、環の計算式と比較して左因子を消去する。左消去も経路帰納で、左単位を判断的に取れば反身の場合は恒等である。よって $h(base)≡a$ と $upright("ap")_(h)(loop)=p$ を得る。@hott-book

$u:cal(U), e:Equiv(El(u),El(u))$ の下で、単価性が与える $idtoequiv_(u,u)$ のファイバー中心を $(p,epsilon)$、$epsilon:idtoequiv_(u,u)(p)=e$ とする。この再帰を一定族 $cal(U)$ と $(u,p)$ に適用する。$loop=refl_(base)$ を仮定すると $r mapsto upright("ap")_(h)(r)$ を作用させて $p=refl_(u)$ を得る。$idtoequiv$ を作用させ、$epsilon$ の逆を合成すると $e=idEquiv_(El(u))$ である。右辺は $J$ の対角分岐に指定した恒等等価である。従って非恒等の自己等価を持つ場合に、円周の生成経路が反身ではないことを検出する条件付きの式である。

== 有限グラフとパラメータ付き押し出し <ja-pushout>

有限有向グラフ $(V,J,s,t)$ に対し、各頂点 $v_(i)$ と各辺 $e_(j):Id(v_(s(j)),v_(t(j)))$ を持つ閉型を加える。動機には $d_(i):C(v_(i))$ と $l_(j):DPath_(C)(e_(j);d_(s(j)),d_(t(j)))$ を与える。各頂点での判断的計算は一主切とし、各辺での計算は $Id(apd_(H)(e_(j)),l_(j))$ の項とする。両端点の型は対応する頂点主切で合う。反復しない一つの左規則と、各実参の交換を用いるので拡張定理が適用される。区間および有限個の円周の楔状グラフを含む。

$Gamma$ 上の型 $S,A,B$ と $f:A[pi_(S)],g:B[pi_(S)]$ を $Gamma . S$ 上に取る。それぞれの写像を $overline(f)=⟨pi_(S),f⟩$、$overline(g)=⟨pi_(S),g⟩$ と書く。押し出し型 $P$ を形成し、点を $i_(A)(a),i_(B)(b)$、経路を
$
  gamma(c):Id_(P)(i_(A)(f[s_(c)]),i_(B)(g[s_(c)]))
$
とする。$i_(A),i_(B)$ は同時に基底を保つ表示文脈への射を表す。$l=i_(A) overline(f)$、$r=i_(B) overline(g)$ とし、動機 $M$ と次の分岐を取る。
$
  Gamma . A &tack.r d_(A):M[i_(A)], \
  Gamma . B &tack.r d_(B):M[i_(B)], \
  Gamma . S &tack.r d_(S):
     Id_(M[r])(tr_(M)(gamma,d_(A)[overline(f)]),d_(B)[overline(g)]).
$
ここで最後の行の $gamma$ は標準な $S$ 変数での経路である。消去を $E_(D)(u)$ とし、二つの点主切は $d_(A)[s_(a)]$、$d_(B)[s_(b)]$ を返す。経路計算項は上の最後の型内で $apd_(H_(D))(gamma)$ と $d_(S)$ を比較する。例えば $H_(D)[i_(A)]$ を $i_(A)=pi_(A)^(+P)s_(i_(A)(q_(A)))$ と分解すると、左規則交換と第１主切により $d_(A)[pi_(A)^(+A)][s_(q_(A))]∼d_(A)$ を得る。右側も同様である。次いで $overline(f),overline(g)$ に沿って制限すると経路計算の型が合う。

$rho$ に沿って $f,g$ を $rho^(+S)$、動機を $rho^(+P)$、三分岐を各所在文脈へ持ち上げて再添字付けする。再添字付け後の写像にプライムを付けると
$
  rho^(+P) i'_(A)∼i_(A) rho^(+A),
  quad rho^(+A) overline(f)'∼overline(f) rho^(+S)
$
である。右側の型についても同じ二式が成り立つ。構成子の交換と $J$ の交換で、全ての型と経路計算項のパラメータが整合する。従って拡張定理は任意のパラメータ文脈に適用される。押し出しの構成子は HoTT Book §6.8 のものである。@hott-book

== 任意の有限正次元球面 <ja-spheres>

$Gamma$ 上で $a:A$、$Gamma . A$ 上で $C$、$b:C(a)$ を取る。$Omega_(0)=A,r_(0)=a,K_(0)=C,b_(0)=b$ として、次のループ型と依存族を外部の自然数について構成する。
#sphereTower
最初の $K_(1)(p)$ は、ループ $p$ に沿って $b$ と $b$ を結ぶ依存経路の型である。次の段では反身ループ $r_(1)=refl_(a)$ が基点になり、移送される $b_(1)=refl_(b)$ 自体が経路である。

$b_(k+1)$ の型は反身移送の判断的計算で得る。$h(a)≡b$ を満たす切断 $h$ に対して $h_(0)=h$、$h_(k+1)(p)=apd_(h_(k))(p)$ とする。帰納仮定 $h_(k)(r_(k))≡b_(k)$ により結果は $K_(k+1)(p)$ 型となり、反身で $b_(k+1)$ に判断的に戻る。$Id$、$J$、反身項と再添字付けのみを使うので、この同時帰納はパラメータ代入に厳密に可換である。

$n>0$ を固定し、閉型 $S^(n)$ に点 $base_(n)$ と $omega_(n):Omega_(n)(S^(n),base_(n))$ を加える。消去データは $D=(C,b,l)$、$l:K_(n)(omega_(n))$ である。消去の点計算は $ind_(D)(base_(n))≡b$ とし、高次計算は
$
  beta_(n)(D):Id_(K_(n)(omega_(n)))(h_(n)(omega_(n)),l)
$
の項とする。$h_(0)$ はそれぞれ $lambda$ 側の標準消去とシークエント側の $H_(D)$ である。点計算が $h_(0)(base_(n))≡b$ を与え、上の帰納が見証の型と交換を与える。従って点主切を備える拡張定理が各 $n$ に適用される。$n=1$ は円周、$n=2$ では反身ループにおける２経路の生成子と３経路の計算見証を持つ。@hott-book

以上の拡張で従来の文脈経路構成は変更されない。新しい全ての文脈を含めて $W$ を定め直しても、同型は $W$ と相対 $J$ を保存し反映する。従って Rezk 局所化と @eq-sections の反復は拡張後も可換である。例えば円周の閉項 $loop$ は基点射の導来自己経路を与え、その計算見証は次の相対経路空間へ写る。

== 入れ子の多項式引数 <hit-polynomial-arguments>

外部の形状 $S,T$ と位置の族 $E,B$ が与えられたとき、多項式の合成を一つの引数テレスコープに展開できる。
#nestedPolynomialFormula

$(s,h):P(Q(X))$ に対し $g(e)=fst(h(e))$ と $f(e,b)=snd(h(e))(b)$ を取り、$((s,g),f)$ に写す。逆写像は $(s,lambda e. pair(g(e),lambda b. f(e,b)))$ を返す。$Pi, Sigma$ の $beta eta$ によって二つの往復は判断的に恒等であり、再添字付けと可換である。有限回の合成は帰納で扱える。形状 $w:S'$ と引数 $f:E'(w) arrow X$ の場合、動機 $C$ の帰納仮定は $Pi_(b:E'(w)) C(f(b))$ となる。展開後に表せる高次境界は同じ変換を端点に適用して見証を保つ。従って @hit-signature-metatheorem が適用できる。外部演算子を不透明なまま用いる場合には、別途その厳密正性と動機の依存持ち上げが必要である。@kaposi-kovacs-hiits

=== 添字付き合成とその依存動機 <hit-indexed-polynomials>

外部添字型を $I,J,K$ とし、形状を $S(i),T(j)$、位置を $E(i,s),B(j,t)$、添字写像を $n(i,s,e):J,m(j,t,b):K$ とする。$P(Y)(i)=Sigma_(s:S(i)) Pi_(e:E(i,s)) Y(n(i,s,e))$ と $Q(X)(j)=Sigma_(t:T(j)) Pi_(b:B(j,t)) X(m(j,t,b))$ の合成について、形状、位置、要求される添字を次で与える。
$ W(i) &= Sigma_(s:S(i)) Pi_(e:E(i,s)) T(n(i,s,e)), \
  D(i,(s,g)) &= Sigma_(e:E(i,s)) B(n(i,s,e),g(e)), \
  r(i,(s,g),(e,b)) &= m(n(i,s,e),g(e),b). $
$P(Q(X))(i)$ と $Sigma_(w:W(i)) Pi_(d:D(i,w)) X(r(i,w,d))$ の間では、順写像に $g(e)=fst(h(e))$ と $f(e,b)=snd(h(e))(b)$ を用い、逆写像に $h(e)=pair(g(e),lambda b.f(e,b))$ を用いる。位置は同じ添字 $r$ を指す。二つの往復は $Pi, Sigma$ の $beta eta$ で判断的に恒等となり、再添字付けと可換である。

$x:X(k)$ に動機 $C(k,x)$ を与えると、展開後の帰納仮定は $Pi_(d:D(i,w)) C(r(i,w,d),f(d))$ である。位置対 $d$ についてのカリー化と二つの射影による逆変換でこれを $e,b$ ごとの仮定に戻せる。$Sigma$-$eta$ で結果添字が合い、$Pi$-$eta$ で関数全体が戻る。$I=K$ とすれば $X(i)$ を返す構成子に使え、この計算を任意の有限の入れ子に反復できる。展開後に良型な境界と計算規則には @hit-binding-rules が適用される。

#include "higher-inductive-semantics.typ"
#include "higher-inductive-infinity-models.typ"
#include "higher-inductive-extraction.typ"
#include "higher-inductive-boundary-normalization.typ"
#include "higher-inductive-presheaf.typ"
#include "higher-inductive-towers.typ"
#include "higher-inductive-conditional-initiality.typ"
#include "higher-inductive-conditional-conservativity.typ"
#include "higher-inductive-filler-refinements.typ"
#include "higher-inductive-base-change.typ"
#include "higher-inductive-unique-lifts.typ"
#include "higher-inductive-homotopy-change.typ"
#include "higher-inductive-cell-sections.typ"
#include "higher-inductive-recursive-lifts.typ"
#include "higher-inductive-recursive-obstruction.typ"
#include "higher-inductive-comparison-path.typ"
#include "higher-inductive-structure-fibration.typ"
#include "higher-inductive-carrier-transport.typ"
#include "higher-inductive-product-transport.typ"
#include "higher-inductive-parametric-section.typ"
#include "higher-inductive-reindexing-obstruction.typ"
#include "higher-inductive-boundary-deformation.typ"
#include "higher-inductive-cap-transport.typ"
#include "higher-inductive-transport-components.typ"
#include "higher-inductive-transport-groupoid.typ"
#include "higher-inductive-transport-winding.typ"
#include "higher-inductive-lift-profiles.typ"
#include "higher-inductive-tower-reindexing.typ"
#include "higher-inductive-effective-descent.typ"
#include "higher-inductive-iterated-descent.typ"
#include "higher-inductive-descent-base-change.typ"
#include "higher-inductive-local-descent.typ"
#include "higher-inductive-derived-sections.typ"
#include "higher-inductive-algebra-pullbacks.typ"
#include "higher-inductive-section-roofs.typ"
#include "higher-inductive-section-roof-example.typ"
#include "higher-inductive-forget-composition.typ"
#include "higher-inductive-coherent-cell-models.typ"
#include "higher-inductive-unary-models.typ"
#include "higher-inductive-finitary-operations.typ"
#include "higher-inductive-coherent-operations.typ"
#include "higher-inductive-tree-monad.typ"
#include "higher-inductive-recursive-test-models.typ"
#include "higher-inductive-coherent-boundaries.typ"
#include "higher-inductive-test-towers.typ"
#include "higher-inductive-composition-models.typ"
#include "higher-inductive-indexed-coherence.typ"
#include "higher-inductive-dependent-coherence.typ"
#include "higher-inductive-dependent-limits.typ"
#include "higher-inductive-infinitary-inputs.typ"
#include "higher-inductive-inverse-sort-diagrams.typ"
#include "higher-inductive-display-fibrations.typ"
#include "higher-inductive-fibrational-tests.typ"
#include "higher-inductive-path-elimination.typ"
#include "higher-inductive-code-elimination.typ"
#include "higher-inductive-code-rectification.typ"
#include "higher-inductive-code-synchronization.typ"
#include "higher-inductive-code-choice-closure.typ"
#include "higher-inductive-shared-code-elaboration.typ"
#include "higher-inductive-shared-code-comparison.typ"
#include "higher-inductive-code-dependency-orders.typ"
#include "higher-inductive-code-definitional-extensions.typ"
#include "higher-inductive-constructor-transport.typ"
#include "higher-inductive-constructor-composition.typ"
#include "higher-inductive-constructor-associativity.typ"
#include "higher-inductive-displayed-rectification.typ"

#include "higher-inductive-displayed-telescopes.typ"
#include "higher-inductive-transfinite-displayed-rectification.typ"
#include "higher-inductive-output-law-rectification.typ"
#include "higher-inductive-overlapping-laws.typ"
#include "higher-inductive-dependent-output-laws.typ"
#include "higher-inductive-diagrammatic-laws.typ"
#include "higher-inductive-cylinder-resolution.typ"
#include "higher-inductive-strict-law-formation.typ"
#include "higher-inductive-split-parameter-formation.typ"
#include "higher-inductive-local-system-formation.typ"
#include "higher-inductive-labelled-tree-formation.typ"
#include "higher-inductive-equivariant-tree-laws.typ"
#include "higher-inductive-quotient-labels.typ"
#include "higher-inductive-erasable-actions.typ"
#include "higher-inductive-recursive-actions.typ"
#include "higher-inductive-mixed-signature-compiler.typ"
#include "higher-inductive-cavallo-harper-fragment.typ"
#include "higher-inductive-indexed-equivalence-compiler.typ"
#include "higher-inductive-iterated-identity-compiler.typ"
#include "higher-inductive-presented-code-compiler.typ"
#include "higher-inductive-graded-arities.typ"
#include "higher-inductive-hierarchical-arities.typ"
#include "higher-inductive-hierarchical-substitution.typ"
#include "higher-inductive-varying-slots.typ"
#include "higher-inductive-root-boundary-extension.typ"
#include "higher-inductive-prescribed-boxes.typ"
#include "higher-inductive-overlapping-tree-boxes.typ"
#include "higher-inductive-moving-label-boxes.typ"
#include "higher-inductive-chart-entering-boxes.typ"
#include "higher-inductive-chart-transition-squares.typ"
#include "higher-inductive-chart-transition-towers.typ"
#include "higher-inductive-supported-transition-substitution.typ"
#include "higher-inductive-product-transition-quotients.typ"
#include "higher-inductive-selected-transition-retractions.typ"
#include "higher-inductive-dependent-selected-profiles.typ"
#include "higher-inductive-pinned-parameter-cubes.typ"
#include "higher-inductive-pinned-dependent-comparison.typ"
#include "higher-inductive-moving-method-domains.typ"

#include "higher-inductive-relative-structure-transport.typ"

#include "higher-inductive-marked-arity-generation.typ"

#include "higher-inductive-fibrant-mark-replacement.typ"

#include "higher-inductive-dependent-mark-replacement.typ"

#include "higher-inductive-arity-syntax-support.typ"

#include "higher-inductive-normalized-method-blocks.typ"

#include "higher-inductive-branching-method-blocks.typ"

#include "higher-inductive-method-cover-saturation.typ"

#include "higher-inductive-relative-saturation-boundaries.typ"

#include "higher-inductive-chart-latching-lifts.typ"
#include "higher-inductive-relative-comparison-corners.typ"
#include "higher-inductive-diagrammatic-comparison-lifts.typ"
#include "higher-inductive-cellular-diagram-latching.typ"
#include "higher-inductive-prefix-cellular-initiality.typ"
#include "higher-inductive-witnessed-cellular-initiality.typ"
#include "higher-inductive-cyclic-conditional-formation.typ"
#include "higher-inductive-cyclic-displayed-induction.typ"
#include "higher-inductive-cyclic-cellular-candidates.typ"
#include "higher-inductive-value-sensitive-candidates.typ"
#include "higher-inductive-guarded-cellular-candidates.typ"
#include "higher-inductive-polynomial-approximation.typ"
#include "higher-inductive-guarded-corner-descent.typ"
#include "higher-inductive-guarded-corner-grammar.typ"
#include "higher-inductive-guarded-boundary-compiler.typ"
#include "higher-inductive-guarded-definitional-extension.typ"
#include "higher-inductive-mutual-face-initiality.typ"
#include "higher-inductive-growing-face-initiality.typ"
#include "higher-inductive-late-face-congruence.typ"
#include "higher-inductive-forced-domain-congruence.typ"
#include "higher-inductive-dependent-demand-indices.typ"
#include "higher-inductive-simultaneous-index-attachment.typ"
#include "higher-inductive-principal-matching-attachments.typ"
#include "higher-inductive-seed-retractions.typ"
#include "higher-inductive-relative-code-beta.typ"
#include "higher-inductive-large-j-choice-obstruction.typ"
#include "higher-inductive-motive-matching-obstruction.typ"
#include "higher-inductive-coded-nesting.typ"
#include "higher-inductive-parameter-adjoints.typ"
#include "higher-inductive-test-base-change.typ"
#include "higher-inductive-unary-coherence-obstruction.typ"
#include "higher-inductive-derived-descent.typ"
#include "higher-inductive-cech-descent.typ"
#include "higher-inductive-algebra-cech-obstruction.typ"
#include "higher-inductive-local-equivalences.typ"
#include "higher-inductive-completed-sections.typ"
#include "higher-inductive-completed-limits.typ"
#include "higher-inductive-local-deformation.typ"
#include "higher-inductive-coherent-deformation.typ"
#include "higher-inductive-nested-deformation.typ"
