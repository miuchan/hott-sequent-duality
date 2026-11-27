#import "../../math/notation.typ": *
#import "../../math/formulas.typ": sectionEquivalence, sectionPullback

= Homotopiaj lokalizoj kaj vojoj en la bildigaj spacoj <homotopy-localization>

Ni unue difinas vojojn inter anstataŭigoj en la sintakso. Poste ni montras kiel la iteraciitaj identectipoj kun fiksitaj randoj kalkulas la vojospacojn post lokalizo.

== Identecaj teleskopoj kaj malfortaj ekvivalentoj

Por kunteksto $Gamma$ konstruu du finmapojn $s_(Gamma),t_(Gamma):P_(Gamma) arrow Gamma$ kaj reflekson $r_(Gamma):Gamma arrow P_(Gamma)$. Estas du striktaj egalecoj $s_(Gamma) r_(Gamma)=t_(Gamma) r_(Gamma)=Idmap$. Por ĉiu motivo sur $P_(Gamma)$ kun donita branĉo sur la reflekso, la teleskopa $J_(Gamma)$ donas ĝian sekcion kun la donita juĝa reflekso-komputo. Por la malplena kunteksto uzu la malplenan teleskopon kaj la donitan branĉon. El la indukta hipotezo por $Gamma$ difinu transporton de $a:A[s_(Gamma)]$ laŭ $p:P_(Gamma)$ al $tr_(A)(p,a):A[t_(Gamma)]$ per $J_(Gamma)$, kun motivo de funkcioj kaj la identeca funkcio en la diagonala branĉo. Ĝia reflekso-komputo estas $tr_(A)(r_(Gamma)(x),a) equiv a$. Metu
$
  P_(Gamma . A)
    =(p:P_(Gamma),\ a:A[s_(Gamma)],\ b:A[t_(Gamma)],\
        e:Id_(A[t_(Gamma)])(tr_(A)(p,a),b)).
$
La du finoj estas $(s_(Gamma)(p),a)$ kaj $(t_(Gamma)(p),b)$, kaj la reflekso sur $(x,a)$ estas $(r_(Gamma)(x),a,a,refl_(a))$. Por la nova elimino unue limigu la motivon al $p=r_(Gamma)(x)$. Tie la lastaj deklaroj estas $a,b:A(x)$ kaj $e:Id_(A(x))(a,b)$. Apliku la ordinaran $J$ al $e$, kun la donita diagonala branĉo, kaj poste $J_(Gamma)$ al $p$ kun la lastaj deklaroj kiel parametroj. Parametroj post la varia vojo estas abstraktitaj per $Pi$ antaŭ elimino kaj reaplikataj poste. La du reflekso-komputoj, kune kun $Pi beta$, donas la postulatan kalkulon. Por sekcio de tuta teleskopo oni eliminas komponanton post komponanto, uzante la antaŭajn reflekso-komputojn por la tipo de la sekva komponanto.

Oni povas reordigi la deklarojn tiel, ke ambaŭ finopoloj antaŭas la vojdeklarojn. Ĉiu fina komponanto dependas nur de antaŭaĵoj de sia propra fino, kaj ĉiu vojkomponanto dependas nur de finoj kaj antaŭaj vojkomponantoj. La inversaj variablo-opoloj do liveras
$
  P_(Gamma) ≅ (x:Gamma,\ y:Gamma,\ I_(Gamma)(x,y)).
$
Tiel oni ricevas $I_(Gamma)(f,g)$ por paralelaj anstataŭigoj $f,g:Delta arrow Gamma$. Ekzemple por $Gamma=(u:cal(U),a:El(u))$ ĝi unue postulas vojon $p:Id_(cal(U))(u,v)$ kaj poste vojon inter $tr_(El)(p,a)$ kaj $b$ en $El(v)$. La konstruo uzas nur etendojn, reindeksadon, $Pi$ kaj $Id$ kun $J$, do ambaŭ strikte inversaj tradukoj konservas ĝin. Teleskopa identeco kaj la parametrohava elimino estas tiuj uzataj ĉe Gambino–Garner kaj Kapulkin–Lumsdaine. @gambino-garner @kapulkin-lumsdaine

Skribu $f∼_(h) g$ se la paro havas vojon en $P_(Gamma)$, aŭ ekvivalente striktan sekcion de $I_(Gamma)(f,g)$. Reflekso venas de $r_(Gamma)$. Inversigo kaj kunmeto sekvas el $J_(Gamma)$. Por kunmeti vojon de $s$ al $t$ kun vojo de $t$ al $z$, tenu $z$ kaj la duan vojon kiel postajn parametrojn, kaj prenu ĝin mem en la diagonalo. Antaŭkompono reindeksas la sekcion. Por postkompono per $u:Gamma arrow Lambda$ apliku $J_(Gamma)$ kun celo $I_(Lambda)(u s,u t)$ kaj prenu reflekson en la diagonalo. Tio faras $∼_(h)$ kongrueco por komponado. En ĉiu propra kuntekstokategorio $cal(C)$ marku la sagojn $f$ kiuj havas inversan anstataŭigon ambaŭflanke ĝis $∼_(h)$. La tiel akirita larĝa subkategorio $W$ estas la inversa bildo de la izomorfioj en $cal(C)\/(∼_(h))$.

La projekcio $s_(Gamma)$ estas homotopia inverso de $r_(Gamma)$. La alia inversa komponaĵo sekvas per $J_(Gamma)$ kun celo $I_(P_(Gamma))(r_(Gamma) s_(Gamma),Idmap)$, kies diagonalo estas reflekso. Ĉiu funktoro renversanta $W$ do identigas $s_(Gamma),t_(Gamma)$, ĉar ambaŭ kunigitaj kun $r_(Gamma)$ donas identecon kaj la bildo de $r_(Gamma)$ estas inversigebla. Tia funktoro identigas ĉiujn $∼_(h)$-parojn. La kvocienta funktoro mem renversas $W$, do la ordinara lokalizo estas precize ĉi tiu homotopia kvociento.

== La Rezk-modelo

Por $m,n≥0$, la Rezk-klasifika diagramo $D(cal(C),W)_(m,n)$ havas la komutajn rektangulojn $[m] times [n] arrow cal(C)$ kun ĉiuj vertikalaj sagoj en $W$. En grado $m$ ĝi estas la nervo de la diagramkategorio kun punkte malforte ekvivalentaj naturaj transformoj. Vizaĝoj kaj degeneroj estas antaŭkomponoj en la du ordaj direktoj. Elektu unu funktoran fibran anstataŭigon $R$ en la modelstrukturo de kompletaj Segal-spacoj. Se $X=R D(cal(C),W)$, ĝia unua vico $i_(1)^*X=X_(dot,0)$ estas kvazaŭkategorio per la dekstra funktoro de Joyal–Tierney. La inkludo de la identecaj vertikaloj, la anstataŭiga mapo kaj la unua vico donas $ell:N cal(C) arrow i_(1)^*X$. La Rezk-lokaliza teoremo diras, ke por ĉiu senfinia kategorio $cal(E)$, antaŭkompono per $ell$ identigas funktorojn el $i_(1)^*X$ kun la plena subkategorio de funktoroj el $N cal(C)$ sendantaj $W$ al ekvivalentoj. Tiel ĉi tiu kvazaŭkategorio prezentas $cal(Q)=cal(C)[W^(-1)]$. @rezk @mazel-gee @joyal-tierney

La izomorfio el la antaŭa sekcio konservas la vojojn kaj la du homotopiajn inversleĝojn, do ĝi kaj sia strikta inverso konservas kaj reflektas $W$. Postkomponi rektangulon per $F$ kaj poste per $G$ reestas la sama rektangulo en ĉiu duobla grado. La komuna $R$ kaj la unua vico konservas ĉi tiujn striktajn inversojn. Ili komutas kun $ell$ per natureco. La rezulta komparo estas strikta izomorfio de la elektitaj simplaj aroj kaj ekvivalento de la prezentataj senfiniaj kategorioj. En la kompletaj Segal-spacoj ĝi ankaŭ izomorfigas la du simplajn fibrojn de $(d_(1),d_(0)):X_(1) arrow X_(0) times X_(0)$ super respondaj objektoj. Reedy-fibreco igas tiujn fibrojn modeloj por la derivitaj bildigaj spacoj. Iliaj komponantaroj estas la Hom-aroj de la ordinara homotopia kvociento.

== Fibracioj kaj konservado de tirreenoj

Prenu kiel fibraciojn la sagojn izomorfajn al teleskopaj projekcioj, kaj kiel anodinajn sagojn la sagojn kun la maldekstra leva eco kontraŭ tiuj fibracioj. Du projekcioj komponiĝas per kunigo de teleskopoj. La tirreeno de $B . Theta arrow B$ laŭ $u:X arrow B$ estas $X . Theta[u] arrow X$ per la universala eco de etendo je ĉiu deklaro. La fina mapo de ĉiu kunteksto estas tia fibracio.

Por $f:X arrow Y$, Gambino kaj Garner faktorigas $f$ per la sago
$
  x mapsto (x,f(x),refl_(f(x)))
    :X arrow (x:X,\ y:Y,\ p:I_(Y)(f(x),y)),
$
kies dua faktoro forgesas $x,p$. La unua havas la maldekstran levon kontraŭ unudeklara projekcio, kaj do ankaŭ kontraŭ ties komponoj kaj izomorfaj prezentoj. La uzata sintaksa hipotezo estas la refleksa $J$ kun posta teleskopo de parametroj, kiun ni ĵus derivas per $Pi$-abstraktado. @gambino-garner

Por kontroli stabilecon de la maldekstra klaso, tiru reen anodinan sagon $i:Y arrow B$ laŭ $B . A arrow B$. Testu la novan sagon $i^+:Y . A[i] arrow B . A$ kontraŭ unudeklara projekcio. Post tirreeno de la cela tipo $C$ al $B . A$, la problemo estas etendi donitan terminon de $Y . A[i]$ al $B . A$. Abstraktu la terminon laŭ la variablo de $A[i]$ kaj uzu la levon de $i$ por la tipo $Pi_(a:A) C$ sur $B$. Apliku la etenditan funkcion al la ĝenerala variablo $a$. Per $Pi beta$ la limigo estas la donita termino. Ripetu por ĉiu deklaro de la teleskopo.

Por fibracio $E=B . Theta arrow B$, la sama konstruo sur la sufikso kun fiksa prefikso $B$ donas relativan vojo-objekton
$
  E arrow^(r^(B)_(E)) P^(B)_(E) arrow^((s^(B)_(E),t^(B)_(E))) E times_(B) E .
$
Post la dependa reordigo la dua sago estas projekcio. La reflekso havas la maldekstran levon. Tiru reen la dekstran fibracion en leva kvadrato al $P^(B)_(E)$ kaj etendu la donitan sekcion de la diagonalo per relativa $J$ komponanton post komponanto. La reflekso-komputo donas striktan plenigon. Por $B=1$ ĉi tio estas ĝuste la antaŭa absoluta vojo-objekto. Sekve la homotopiaj ekvivalentoj de ĉi tiu tribo estas la elektitaj sagoj de $W$, kaj la teoremo de Kapulkin–Szumiło donas Brown-fibracian kategorion kun ĉiuj objektoj fibraj kaj kofibraj. @kapulkin-szumilo

En la ordinara nervo la bildigaj spacoj estas diskretaj, do ordinara tirreeno estas ankaŭ tirreeno tie. La Brown-aksiomoj plenumas la hipotezojn de Difino 7.4.12 de Cisinski kun ĉiuj objektoj fibraj. La Propozicio 7.5.6, kun la preciza signifo de maldekstra ekzakteco en Difino 7.5.2, donas
$
  overline(X times_(B) E) ≃ overline(X) times_(overline(B)) overline(E)
$
por ĉiu tirreeno laŭ fibracio, kaj ĝi konservas la finan objekton. La sama aserto validas en la Rezk-prezentata lokalizo per ĝia universala eco. @cisinski

== La derivita sekcia teoremo <derived-section-theorem>

Fiksu $u:X arrow B$, projekcion $p:E arrow B$, kaj $a,b:X arrow E$ kun $p a=p b=u$. Skribu $M=Map_(cal(Q)_(slash overline(B)))(overline(u),overline(p))$. La du striktaj trianguloj difinas la punktojn $overline(a),overline(b)$ en $M$. Por dependa projekcio $q:D arrow X$, la derivita sekcia spaco estas $Sect^(infinity)_(X)(D)=Map_(cal(Q)_(slash overline(X)))(Idmap_(overline(X)),overline(q))$.

*Teoremo.* La instancigita relativa identecteleskopo donas la jenan naturan ekvivalenton, kun $D_(a,b)=X . I_(E\/B)(a,b)$.

#sectionEquivalence

La kvadrato, kiu difinas $D_(a,b)$, estas strikta retrotiraĵo en la sintakso.
#sectionPullback

*Pruvo.* La antaŭa tirreena rezulto identigas $overline(E times_(B) E)$ kun la produkto en la tranĉaĵo super $overline(B)$, kaj $(a,b)$ tiras reen la projekcion $P^(B)_(E) arrow E times_(B) E$. La relativan reflekson la lokalizo faras ekvivalento, do la lokalizita du-fina sago prezentas la diagonalon de $overline(p)$ en tiu tranĉaĵo. Apliku $Map(overline(u),-)$ al la tirreena kvadrato. Ĝi donas homotopian tirreenon de spacoj super $M times M$, kun maldekstra bazo $Map(overline(u),overline(u))$. Prenu la homotopian fibron ĉe ties identeca punkto. Tiu punkto estas sendita al $(overline(a),overline(b))$, do dekstre estas ĝia vojospaco. Maldekstre la duobla tranĉaĵo estas la tranĉaĵo super $overline(X)$, kio donas la derivitan sekcian spacon. Por $v:X' arrow X$ la sama tirreeno reindeksas la teleskopon al $I_(E\/B)(a v,b v)$ kaj la vojon per antaŭkompono kun $overline(v)$. $square$

== Iteracio kun fiksitaj randoj

Por la iteracio komencu per $D_(0)=X times_(B) E$, $M_(0)=M$. Elektu du striktajn sekciojn $a_(n),b_(n)$ de $D_(n) arrow X$. Difinu
$
  D_(n+1) &= X . I_(D_(n)\/X)(a_(n),b_(n)), \
  M_(n+1) &= Path_(M_(n))(tilde(a)_(n),tilde(b)_(n)),
$
kie la tildoj estas la respondaj punktoj sub la antaŭa ekvivalento. La baza tirreena komparo donas $M_(0)≃Sect^(infinity)_(X)(D_(0))$. Ĉiu sekva paŝo aplikas @derived-section-theorem kun bazo $X$ kaj bazmapo $Idmap_(X)$. Ĉar $D_(n+1) arrow X$ denove estas dependa projekcio, $M_(n)≃Sect^(infinity)_(X)(D_(n))$ por ĉiu finia serio de fiksitaj randoj. Por $B=1$ kaj $E=(z:A)$ la nula sekcio estas termino de $A$ en $X$. Elektu du tiajn terminojn $f,g$. En la unua grado sekcio estas $p:Id_(A)(f,g)$. Elektu tie $p,q$. En la dua grado sekcio estas $alpha:Id_(Id_(A)(f,g))(p,q)$, ankoraŭ en $X$. Kun pluraj deklaroj la relativa teleskopa regulo donas la saman priskribon komponanto post komponanto.

La komponantoj $pi_(0) M_(n)$ estas la striktaj sekcioj de $D_(n) arrow X$ modulo relativa teleskopa homotopio. Por vidi tion, prenu la plenan fibracian subtranĉaĵon de $cal(C) slash X$. Ĝi heredas la tribstrukturon. La maldekstra leva klaso tie koincidas kun la klaso de la ĉirkaŭa kategorio, ĉar oni povas tiri reen ajnan levproblemon al la cela objekto, igante ĝiajn du koncernajn objektojn fibraj super $X$. Ĉiu triviala fibracio havas sekcion, kaj sekcio estas aŭtomate super $X$. La malfortaj ekvivalentoj do estas la relativaj homotopiaj ekvivalentoj. Teoremo 7.5.18 kaj Korolario 7.6.13 de Cisinski identigas la lokalizon de tiu fibracia subtranĉaĵo kun $cal(Q)_(slash overline(X))$. Reapliku tie la pruvon pri la ordinara homotopia kvociento, nun kun relativa $r,s,t$. La Hom-aro el $Idmap_(X)$ al $D_(n) arrow X$ estas ĝuste la sekcia kvociento. Elektante la saman bazan sekcion kiel ambaŭ finojn kaj poste la iteraciitajn refleksojn, oni ricevas reprezenton de la elementoj de $pi_(n)(M)$. Ĉiuj konstruoj estas konservataj de la strikta CwF-izomorfio, do ankaŭ la komparoj kun la Rezk-fibroj. @kapulkin-szumilo @cisinski
