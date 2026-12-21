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

Per indukto sur la derivarboj oni kontrolas ĉi tiun tradukon por tipataj termoj de $Pi$, $Sigma$, $Id$ kaj la Tarski-kerno ĉe ĉiu deriva profundo. Ĉiu elimino tradukiĝas al maldekstra kapo tranĉita per la sekcio de la ĉeftermo. La legado redonas la skribitan termon kaj ĝian dependan rezultotipon. La ĉefaj tranĉoj legiĝas kiel tipataj beta-egalaĵoj stabilaj sub samtempa anstataŭigo. Oni ankaŭ konstruas ateston, ke la identa funkcio estas ekvivalento, per la fibraj centroj kaj dependa kuntiro per $J$. Oni kontrolas ankaŭ la formadon de $idtoequiv$, la fermitan tipon de $ua$ kaj la reindeksadon de $ua$ deklarita kiel parametro.

La struktura komparo ankaŭ iras de tipataj sekvencaj arboj al sendependaj termoderivoj kaj samtempaj anstataŭigaj tuploj. Ĉe primitiva kapo la inversa traduko aplikas la respondan eliminilon al la efektiva plej nova variablo. La kompililo rekonstruas la kapon per tipata interŝanĝo kaj la egaleco por tranĉi levitan projekcion per la sekcio de tiu variablo. La pruvo rekursas tra ĉiuj sekvencaj konstrukciiloj, inkluzive de daŭrigoj kaj tranĉoj. En la terma direkto, legado de la kompilita arbo redonas la originan derivon per la lokaj termaj egalecoj por dependa anstataŭigo kaj sekcioj. La rondiro konservas ĉiun ligitan branĉon de sum- kaj identec-elimino, kaj la trivarian identecan motivon.

Je fiksa skribita juĝo la kompililo kaj la inversa traduko donas reciproke inversajn mapojn sur la sendepende generitaj strukturaj kvocientoj, konservante samtempan anstataŭigon kaj kunmetadon. Por ĉiu el la tri ĉefaj beta-paŝoj, la terma redukto kaj la responda sekvenca ĉeftranĉo korespondas ambaŭdirekte sur tiuj strukturaj klasoj. Ĉe produkta eta la kompilita arbo estas la kontrolita sekvenca ekspansio.

Oni ankaŭ kontrolas la primitivan konstanton $ua$ en ambaŭ prezentoj kaj ĝian anstataŭigan regulon ĉe la fermita deklarita tipo. Oni kontrolas formadon, abstraktadon, aplikon kaj la beta-, eta- kaj reindeksajn leĝojn de dependaj produktoj en la tipata juĝa kategorio. Oni la du tradukoj estas reciproke inversaj sur la kvocientoj generitaj de la kontrolitaj kuntekstaj beta- kaj produkta eta-reguloj ĉe fiksa skribita tipo. Tiuj reguloj ampleksas anstataŭigon, konvertiĝon kaj la dependajn branĉojn de suma kaj identeca elimino.

En la tipata juĝa kategorio, oni pruvas, ke formado de dependaj sumoj komutas kun anstataŭigo kaj ke elimino ĉe la ĝenerala paro komputiĝas al la origina branĉo en la reindeksita motivo. Oni kontrolas la reindeksadon de identeca formado kaj refleksiveco kaj la regulon de elimino ĉe la relativa refleksiveca anstataŭigo. La komputa kvociento traktas juĝajn ŝanĝojn de la argumento en dependa apliko, de la unua ero de dependa paro kaj de la ĉefaj datumoj en suma aŭ identeca elimino. Ambaŭ tradukoj kontrolas la rezultajn dependajn tipkonvertiĝojn.

Oni konstruas la montran projekcion de la Tarski-universo kaj ĝian ĝeneralan malkodan familion. Retrotiri la familion laŭ la nomo de kodo donas ĝian malkodon. La produktaj kaj sumaj kodoj komutas kun anstataŭigo ĉe la juĝaj kodklasoj, kaj iliaj malkodoj estas la respondaj dependaj produktoj kaj sumoj. Oni legas ĉiun kuntekstan komputon kiel tipatan juĝan egalecon, konservante la originan skribitan rezulttipon ĉe ĉiu flanko. La du legadoj komutas kun samtempa anstataŭigo kaj atingas ĉiun juĝon en la tipata kvociento.

Oni retrovas la efektivajn premisojn kaj la ĉefan rezulttipon ĉe la kapo de ĉiu kontrolita komentita termino. Inversio de suma elimino ekzemple liveras la branĉon sub du deklaroj, ankaŭ kiam la origina tipado finiĝas per samtempa anstataŭigo. Oni tiamaniere rekonstruas la efektivajn sekvencajn tranĉojn de la tri ĉefaj beta-reguloj. Oni tiam reflektas ĉiun generanton de tipata egaleco, inkluzive de reindeksado laŭ juĝe egalaj opoj kaj ŝanĝoj de dependaj komentoj. Du derivaj atestoj de la sama skribita termino kaj tipo prezentas unu juĝon en tiu kvociento. Pro tio la du legadoj estas bijekcioj. Por anstataŭigoj, oni komparas la sendepende legitajn koordinatojn ĉe iliaj efektivaj serĉotipaj familioj. Kompilado kaj inversa legado estas strikte inversaj funktoroj, kiuj konservas la originajn teleskopojn, identojn kaj kunmeton.

Oni donas fenditan komprenon al ambaŭ kategorioj per iliaj originaj termoklasoj. La reciproke inversaj tradukoj konservas reindeksadon de tipoj kaj terminoj, la elektitan kuntekstan etendon, projekcion, ĝeneralan terminon kaj parigon. Ĉe skribita opo ilia reindeksado estas la origina anstataŭigo en deriva arbo.
