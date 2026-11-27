#import "../../shared/notation.typ": *
#import "../../shared/formulas.typ": cwfResult, headTranslations, headRoundtrip

= 依存型と公理的単価性の構文同型 <dependent-calculus>

== 構造と型規則 <ja-dependent-rules>

型理論を固定する。文脈は有限テレスコープ、代入 $sigma:Delta arrow Gamma$ は順次型の合う項の列である。項の型、その動機、分岐は構文に明記し、束縛名は $alpha$ で同一視する。型と項の判断的等式は指定された計算と型付き合同で生成する。その代入は型注釈と動機にも入り、束縛の下で持ち上げる。文脈等式は先頭から宣言の型を比較する。後続の境界はその等式に沿って変換する。代入の等式も成分ごとに取る。これにより空文脈、文脈拡張、射影、最後の変数が指定された族付き圏（CwF）を得る。

シークエント側は @ja-ctx と同じ構造規則を持つ。ただし、$rho^(+A):Delta . A[rho] arrow Gamma . A$ であり、$q_(A):A[pi_(A)]$ である。二成分の再構成から
$
  ⟨rho,t⟩=rho^(+A)s_(t),
  quad ⟨rho,t⟩sigma∼⟨rho sigma,t[sigma]⟩,
  quad s_(t) rho∼rho^(+A)s_(t[rho])
$ <ja-cut-reindex>
を得る。依存変数を切ると、後続宣言は切断を順に持ち上げて再添字付けする。交換は依存関係に適合する置換に限る。これらの構造等式で目標の長さを減らし、任意の代入を最後の射影、切断とその持ち上げの合成に分解できる。

以下では $A$ は $Gamma$ 上の型、$B$ は $Gamma . A$ 上の型とする。$Pi(A,B)$ は右規則 $lambda b$ と適用 $app(f,a):B[s_(a)]$ を備え、判断的 $beta,eta$ を課す。$Sigma(A,B)$ には対 $pair(a,b)$ があり、動機 $C$ の依存消去 $ind_(S)(C,d,u)$ の型は $C[s_(u)]$ である。同一視型 $Id_(A)(a,b)$ には反身項 $refl_(a)$ と一般形の経路帰納 $J$ がある。動機 $C$ は $(Gamma,x:A,y:A,p:Id_(A)(x,y))$ 上にある。対角分岐 $d$ と主項 $p:Id_(A)(a,b)$ に対し、$J(C,d;a,b,p)$ は $C[⟨Idmap,a,b,p⟩]$ 型となる。依存消去の判断的計算を次に示す。等同性反映と判断的証明無関係性は仮定しない。@hott-book
$
  app(lambda b,a)&≡b[s_(a)], quad lambda(app(f[pi_(A)],q_(A)))≡f, \
  ind_(S)(C,d,pair(a,b)) &≡ d[⟨Idmap,a,b⟩], \
  J(C,d;a,a,refl_(a))&≡d[s_(a)].
$ <ja-dep-beta>

シークエントの形成と右規則は同じ前提を明示的代入で表す。独立した左規則を $Gamma . P_(D) tack.r H_(D):R_(D)$ と書く。各 $D$ は基底上のデータ、動機、束縛された分岐を含む。

- $Pi_(L)$ では $P_(D)=Pi(A,B)$、引数 $a:A$ を与え、$R_(D)=B[⟨pi,a[pi]⟩]$ とする。
- $Sigma_(L)$ では $P_(D)=Sigma(A,B)$、$C$ は $Gamma . P_(D)$ 上の型とする。$m=⟨pi pi,pair(x,y)⟩:Gamma . A . B arrow Gamma . P_(D)$ とおく。分岐は $Gamma . A . B tack.r d:C[m]$、結果族は $C$ である。
- $Id_(L)$ では $P_(D)=Id_(A)(a,b)$ とする。$T_(A)=(Gamma,x:A,y:A,e:Id_(A)(x,y))$ 上に動機 $C$ を取る。対角 $r_(A)=⟨pi,q,q,refl_(q)⟩:Gamma . A arrow T_(A)$ に対する分岐は $d:C[r_(A)]$ である。結果族は $C[delta_(a,b)]$、ただし $delta_(a,b)=⟨pi,a[pi],b[pi],q⟩$ である。

任意の主証明 $u$ に対し $E_(D)(u)=H_(D)[s_(u)]:R_(D)[s_(u)]$ とする。継続 $k:K$ が $(Gamma . P_(D)) . R_(D)$ にあれば、左規則 $L_(D)(k)$ の型を $K[s_(H_(D))]$ とし、$L_(D)(k)∼k[s_(H_(D))]$ を課す。主切は $lambda$、対、反身項を切り入れた場合に、それぞれ
$
  b[s_(a)], quad d[⟨Idmap,a,b⟩], quad d[s_(a)]
$
を返す。最後の等式では両端点を $a$ とする。$delta_(a,a)s_(refl_(a))∼r_(A) s_(a)$ なので両辺は同じ型を持つ。$Sigma$ の型は $m⟨Idmap,a,b⟩∼s_(pair(a,b))$ で整合する。抽象の $eta$ は、弱めた関数を新しい末変数へ $E$ で適用し再抽象すると元の関数になるという式である。

形成、右規則とコードには、直近の構成子を再添字付けが通過する式を設ける。束縛された実参に対して $rho$ を持ち上げる。左規則の交換は
$
  H_(D)[rho^(+P_(D))]∼H_(D[rho])
$ <ja-dependent-head>
である。$Sigma$ では動機に $rho^(+P_(D))$、分岐に $A,B$ の２回の持ち上げを使い、$rho^(+P_(D))m'=m rho^(+(A,B))$ を対の成分ごとに比較する。$Id$ では $T_(A)$ 上の３回の持ち上げを $rho^(T)$ と書くと、
$
  rho^(T) r_(A[rho])∼r_(A) rho^(+A),
  quad rho^(T) delta_(a[rho],b[rho])∼delta_(a,b)rho^(+P_(D))
$
である。両式は射影、変数、反身項の交換から従う。したがって置換後も動機と結果族の型が整合する。交換は基本構造ステップについて課し、分解と持ち上げの合成律で任意の $rho$ に拡張する。@ja-cut-reindex と合わせて $E_(D)(u)[rho]∼E_(D[rho])(u[rho])$ を得る。

== Tarski 宇宙と厳密な往復 <ja-dependent-inverse>

宇宙 $cal(U)$ は一つとし、コード $u:cal(U)$ を $El(u)$ に復号する。$Pi,Sigma,Id$ のコード構成子と、その復号が対応する型形成に判断的に等しいという三式を指定する。例えば $v:cal(U)$ が $Gamma . El(u)$ 上にあり、$a,b:El(u)$ が基底上にあるとき、
$
  El(hat(Pi)(u,v)) &≡ Pi(El(u),El(v)), \
  El(hat(Sigma)(u,v)) &≡ Sigma(El(u),El(v)), \
  El(hat(Id)(u,a,b)) &≡ Id_(El(u))(a,b).
$
閉じた単価公理 $ua$ の型は $Pi_(u,v:cal(U)) isEquiv(idtoequiv_(u,v))$ である。ここで
$
  isContr(X)&=Sigma_(c:X)Pi_(z:X)Id_(X)(c,z), \
  Fib_(f)(y)&=Sigma_(x:X)Id_(Y)(f(x),y), \
  isEquiv(f)&=Pi_(y:Y)isContr(Fib_(f)(y)).
$
また $Equiv(X,Y)=Sigma_(f:X arrow Y) isEquiv(f)$ である。恒等の等価性の中心は $(y,refl_(y))$、縮約は $J$ と $Sigma$ 消去で構成する。これを対角分岐として $J$ で $idtoequiv_(u,v)$ を定める。シークエントでは同じ式を構成し、消去には $E$ を使用する。閉項の弱化は終射に沿う。$ua$ に固有の判断的簡約はない。@hott-book

*定理。* この依存 $lambda$ 構文と局所等式で割ったシークエント構文は厳密に同型な CwF をなし、上記のすべての型構造と単価閉項を保つ。
#cwfResult

*証明。* $F$ は明示的な構造導出を列として読み、$X[rho]$ を同時代入で実行する。$E_(D)^(T)$ を $lambda$ 側の消去とすると、翻訳は次のとおりである。
#headTranslations
また $F(E_(D)(u))≡E^(T)_(F(D))(F(u))$ は $pi s_(F(u))=Idmap$ と $q[s_(F(u))]=F(u)$ から出る。束縛下も持ち上げの合成律で同じ計算になる。構造律、各交換、主切、宇宙の復号を順に見ると、それぞれ列の律、同時代入の再帰、指定された判断的計算に写る。公理の型は公理を使わずに比較できる。

$G$ は逆に、末変数を弱めて変数を読み、代入列を @ja-cut-reindex の対で組み、$E_(D)^(T)(u)$ を $E_(G(D))(G(u))$ に写す。同時代入の補題は式の構成と型付けの同時帰納法で示す。変数の場合は代入列の該当成分を読み、束縛では旧成分の弱化と新末変数を付け加える。構成子の下では交換式、消去の下では @ja-dependent-head と切断の交換を使う。これで捕獲を避けて実行した式に $G$ を施すことと、$G$ の後で明示的に再添字付けすることが一致する。
$
  G(X[sigma])∼G(X)[G(sigma)].
$
代入列の型境界も先頭からこの補題で整合させる。従って $G$ は $beta,eta$、復号と同余を保つ。この計算により $F G$ は恒等であり、$G F$ の左規則の場合は
#headRoundtrip
である。最後は $pi^(+P_(D))s_(q)∼Idmap$ である。他の節点は代入補題と成分の一意性で復元する。従って両翻訳は商上で逆であり、同一シークエントの証明の局所等式は $F$ によって判断的等式へ写り、かつ反映される。内部の $Id$ とその項は構文の構成子として保存されるので、反復同一視も任意の有限深さで保存される。$square$

この証明を規則の部分集合に制限すれば、依存 $Pi$ の断片と $Pi,Sigma,Id$ の断片にも厳密同型が得られる。宇宙を入れる前にも、例えば $x:O tack.r B(x)  upright("type")$ の原始型族を許せば、$f:Pi_(x:O)B(x),a:O$ における $B(a)$ へ左規則を適用できる。族のパラメータ再添字付けは両側で同じ規則を用いる。単一代入から複代入を得る問題は SSC でも扱われるが、ここでは論理左規則とその依存的な計算を同時に比較する。@kaposi-xie
