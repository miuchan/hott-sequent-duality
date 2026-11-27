#import "../../math/notation.typ": *
#import "../../math/formulas.typ": cwfResult, headTranslations, headRoundtrip

= Dependa sintakso kun identectipoj kaj unuvalenteco <dependent-calculus>

La dependa kunteksto estas teleskopo. Por $rho:Delta arrow Gamma$ kaj tipo $A$ en $Gamma$, la levo nun havas fonton $Delta . A[rho]$. La simplatipaj strukturaj leĝoj validas kun tiu fonto, kaj kun $q_(A):A[pi_(A)]$ en $Gamma . A$. La dua komponanto de $⟨rho,t⟩$ havas tipon $A[rho]$. La du komponantaj leĝoj kaj la rekonstrua leĝo donas la universalan econ de kunteksta etendo, kaj
$
  ⟨rho,t⟩ compose sigma=⟨rho compose sigma,t[sigma]⟩,
  quad
  s_(t) compose rho=rho^(+A) compose s_(t[rho]).
$
En la sekventa sintakso ĉi tiuj estas derivitaj juĝaj egalecoj. Interŝanĝo postulas, ke la reordigataj deklaroj restu bonformaj. Ekzemple, oni povas interŝanĝi du najbarojn kies tipoj jam ekzistas en la komuna prefikso. Kuntiro ripetas konforman variablon kaj reindeksas la postajn tipojn. La struktura rekonstrua leĝo plu malkomponas ĉiujn sagojn en levitajn unuopajn projekciojn kaj tranĉojn.

== La elektita teorio

La termoflanko uzas anotitajn konstruojn kaj kapt-evitan samtempan anstataŭigon en ĉiuj anotacioj, motivoj kaj branĉoj. Kunteksta egaleco estas komparata prefikso post prefikso. Termoŝanĝo laŭ juĝe egalaj tipoj ne aldonas novan termosimbolon. La logikaj reguloj estas la jenaj.

- Por $Pi(A,B)$, kun $B$ en $Gamma . A$, la enkonduko estas $lambda b$. Apliko $app(f,a)$ havas tipon $B[s_(a)]$. Estas la juĝaj leĝoj $app(lambda b,a) equiv b[s_(a)]$ kaj $lambda(app(f[pi],q)) equiv f$.
- Por $P=Sigma(A,B)$, la enkonduko estas $pair(a,b)$ kun $b:B[s_(a)]$. La motivo $C$ situas en $Gamma . P$. La branĉo $d$ en $Gamma . A . B$ havas tipon $C[m]$, kie $m$ konservas la bazon kaj donas la paron de la du novaj variabloj. La elimino $ind_(Sigma)(C,d,u):C[s_(u)]$ donas sur paro la juĝan rezulton $d[⟨Idmap,a,b⟩]$.
- Por $Id_(A)(a,b)$, la enkonduko estas $refl_(a)$. Skribu $Theta(A)=(Gamma,x:A,y:A,e:Id_(A)(x,y))$ kaj $r_(A)=⟨pi_(A),q_(A),q_(A),refl_(q_(A))⟩$. La motivo $C$ estas en $Theta(A)$, la branĉo $d:C[r_(A)]$ en $Gamma . A$. La rezulto $J(C,d;a,b,p)$ havas tipon $C[⟨Idmap,a,b,p⟩]$. La juĝa komputo estas
  $
    J(C,d;a,a,refl_(a)) equiv d[s_(a)].
  $

La Tarski-universo $cal(U)$ havas malkodadon $El$ kaj kodojn por $Pi,Sigma,Id$, kun la tri juĝaj leĝoj kiuj malkodas ĉiun kodon al la responda tipo el la malkoditaj datumoj. Ĝi estas la elektita ununivela universo, sen supozo ke $cal(U)$ kodas sin aŭ ĉiun ĉirkaŭan tipon. Difinu
$
  isContr(A) &= Sigma_(c:A) Pi_(z:A) Id_(A)(c,z), \
  isEquiv(f) &= Pi_(y:B)isContr(Sigma_(x:A)Id_(B)(f(x),y)), \
  Equiv(A,B) &= Sigma_(f:A arrow B)isEquiv(f).
$
La identeca funkcio havas centre kuntireblajn fibrojn. Por ĝia fibro super $y$, la centro estas $(y,refl_(y))$ kaj la kuntiriĝo uzas $J$ sur la vojo $x=y$ de ĉiu paro $(x,p)$ kaj $Sigma$-eliminon. Per $J$ en $cal(U)$ oni ricevas $upright("idtoeq")_(u,v):Id_(cal(U))(u,v) arrow Equiv(El(u),El(v))$ kun la identeca ekvivalento en la diagonala branĉo. La sola unuvalenta aksiomo estas elektita fermita termo
$
  ua : Pi_(u:cal(U)) Pi_(v:cal(U)) isEquiv(upright("idtoeq")_(u,v)).
$
Laŭ ĉi tiu prezento, la termino estas uzebla per malfortigo kaj la juĝaj komputreguloj estas tiuj jam listigitaj. La universo estas Tarski-stila, dum la identeca kaj aksioma strukturoj estas la elektita Book-HoTT-stilo. @hott-book

== Sendependaj maldekstraj reguloj

La sekventa flanko havas proprajn formadojn, dekstrajn regulojn, universo-kodojn kaj fermitan aksiomon. Por ĉiu elimino elektu kapdatumojn $D$, ĉefan tipon $P_(D)$ kaj rezultfamilion $R_(D)$ en $Gamma . P_(D)$. La maldekstra regulo formas $H_(D):R_(D)$ tie. La ĝenerala elimino uzas la eksplicitan tranĉon $E_(D)(u)=H_(D)[s_(u)]$. La tri kapoj estas:

- Por $Pi(A,B)$ kun argumento $a:A$, la rezulto estas $B[⟨pi,a[pi]⟩]$.
- Por $Sigma(A,B)$ kun motivo $C$ kaj branĉo $d:C[m]$ en $Gamma . A . B$, la rezulto estas ĝuste $C$ en la etendo per la sumtipo.
- Por $Id_(A)(a,b)$ kun motivo $C$ en $Theta(A)$ kaj branĉo $d:C[r_(A)]$, la rezulto estas $C[delta_(a,b)]$ kun $delta_(a,b)=⟨pi,a[pi],b[pi],q⟩$.

Ekzemple, estu $B$ familio super $x:A$, kaj estu $a:A$ en la baza kunteksto. La maldekstra kapo por $Pi$ uzas freŝan hipotezon $f:Pi_(x:A) B(x)$ kaj pruvas $B(a)$ malfortigitan laŭ la projekcio kiu forgesas $f$. Se la baza kunteksto enhavas termon $u$ de tiu funkcia tipo, tranĉo laŭ $s_(u)$ donas pruvon de $B(a)$ en la baza kunteksto. Tio estas la dependa apliko $u(a)$ en la termosintakso.

Al $H_(D)$ eblas aldoni daŭrigan pruvon $k:K$ en $Gamma . P_(D) . R_(D)$, kun loka ekspansio $L_(D)(k)∼k[s_(H_(D))]$. Ĝia tipo estas $K[s_(H_(D))]$. Formadoj, dekstraj reguloj kaj kodoj interŝanĝiĝas kun bazaj strukturaj paŝoj. Parametro en dependa etendo laŭiras la levon de la paŝo. La ĉefa interŝanĝo estas
$
  H_(D)[rho^(+P_(D))]∼H_(D[rho]).
$
Por la sumo, la branĉo laŭiras la levon tra $A,B$ kaj la motivo tra $P_(D)$. La diagonalaj kaj parigaj mapoj interŝanĝiĝas kun tiuj levoj, ĉar iliaj komponantoj, inkluzive de paro kaj reflekso, faras tion. Por identeco, la motivo laŭiras la levon tra ĉiuj tri deklaroj de $Theta(A)$, kaj la branĉo tra $A$. Per komparo de komponantoj,
$
  rho^(Theta) compose r_(A[rho]) &∼ r_(A) compose rho^(+A), \
  rho^(Theta) compose delta_(a[rho],b[rho])
    &∼ delta_(a,b) compose rho^(+P_(D)).
$
Do la motivo, branĉo kaj rezulttipo renkontiĝas en la samaj dependaj tipoj. La bazaj ĉeftranĉoj estas
$
  H_(D_(Pi))[s_(lambda b)] &∼ b[s_(a)], \
  H_(D_(Sigma))[s_(pair(a,b))] &∼ d[⟨Idmap,a,b⟩], \
  H_(D_(Id))[s_(refl_(a))] &∼ d[s_(a)] quad "ĉe" (a,a).
$
En la unua linio la korpo $b:B$ estas en $Gamma . A$. En la dua, $a:A$ kaj $b:B[s_(a)]$ estas en $Gamma$, kaj $⟨Idmap,a,b⟩$ aldonas tiujn du komponantojn laŭorde. En la tria la du randoj estas juĝe egalaj. Post konverto, $delta_(a,a) compose s_(refl_(a))∼r_(A) compose s_(a)$ donas la saman rezulttipon. Por $Pi$ aldoniĝas la funkcia $eta$-ekspansio per derivita apliko. La universo havas la tri lokajn malkodajn leĝojn. La fermita aksiomo havas la tipon supre skribitan kun la ĉi-flankaj derivitaj eliminoj.

== Strikta komparo kaj provegaleco

La kategorio kun familioj (CwF) de ĉiu flanko estas la kvociento laŭ la propra tipita kongrueco. La sekventa kongrueco estas generita de la deklaritaj lokaj leĝoj kaj kontekstaj konstruoj. La paro kaj ĝiaj du komponantoj atestas la CwF-etendon en la kvociento. La tradukoj $F,G$ strikte konservas ĝin kaj la elektitan tipstrukturon.

#cwfResult

*Pruvo.* $F$ legas reindeksadon kiel samtempan anstataŭigon. La du elimintradukoj estas la jenaj, kun $E^(T)$ por la termoflanka operacio.

#headTranslations

La bildo de la kapo havas la postulatan tipon. Ekzemple por identeco la aplikita motivo laŭ la tri novaj komponantoj havas precize la indekson $F(delta_(a,b))$. Tranĉante per $s_(F(u))$ oni reakiras $F(D)$ kaj la ĉefan termon $F(u)$, ĉar $pi compose s_(F(u))=Idmap$ kaj la lasta komponanto estas $F(u)$. Ĉiuj ĉeftranĉoj do legiĝas kiel la respektivaj komputoj. La interŝanĝoj trairas ĉiujn parametrojn laŭ la koncernaj levoj. La daŭriga regulo legiĝas kiel anstataŭigo de la ĝenerala eliminrezulto. La fermita aksiomo jam havas la saman tipon post traduko de ĝia senaksioma tipoesprimo.

$G$ legas variablojn per la projekcioj al iliaj deklaroj, strukturan opolon per rekonstruo, kaj ĉiun termoflankan eliminon kiel $E_(D)(u)$. Unue la du komponantoj movas $s_(u)$ trans $rho$. Poste la kapinterŝanĝo movas la levon tra $H_(D)$.
$
  E_(D)(u)[rho]
    &∼ H_(D)[s_(u) compose rho] \
    &∼ H_(D)[rho^(+P_(D))][s_(u[rho])] \
    &∼ E_(D[rho])(u[rho]).
$
La interŝanĝoj por aliaj konstruoj same etendiĝas de bazaj paŝoj al iliaj komponoj. Por tipo aŭ termo $X$ en $Gamma$ kaj $sigma:Delta arrow Gamma$, apliku samtempan indukton pri tipado, juĝa egaleco kaj anstataŭigaj opoloj. Ĉe ligilo kun tipo $A$, la indukta hipotezo pri $A$ akordigas la fontajn tipojn. La du komponantoj tiam donas $G(sigma^(+A))∼G(sigma)^(+G(A))$. Konverto uzas la induktan hipotezon pri la egaleco de la koncernaj tipoj. Tiel rezultas
$
  G(X[sigma])∼G(X)[G(sigma)].
$
Por dependa opolo oni konstruas la prefikson antaŭ traduki la tipon de la sekva komponanto. Por la identeca elimino la ĵus kontrolitaj diagonala kaj kompleta motivo-indeksoj donas la konvertojn. Sekve la traduko konservas la juĝan egalecderivon kaj la elektitan aksiomon.

$F G$ estas identeco per indukto, ĉar tranĉi la bildon de $H_(D)$ efektivigas ordinare la eliminon. Por $G F$ ĉe la sekventa kapo oni havas

#headRoundtrip

La lasta paŝo estas la rekonstrua leĝo $pi^(+P_(D)) compose s_(q)=⟨pi,q⟩=Idmap$. La daŭrigo unue ekspansias; ĉe eksplicita anstataŭigo utilas ĝia konservado kaj ĉe struktura sago la unika komponanta rekonstruo. Tio pruvas la striktan inversan rilaton. Por du pruvoj de la sama sekvento do
$
  pi_(1)∼pi_(2) quad ⇔ quad F(pi_(1)) equiv F(pi_(2)).
$
La inversa implico aplikas $G$ kaj la du rondirojn. La konservo de $Id$ kaj $J$ konservas je ĉiu finia profundo la internajn iteraciajn identectipojn, iliajn termojn kaj iliajn randdatumojn. $square$
