#import "../../math/notation.typ": kan

#let Box = math.op("Box")

== Klasifikilo de elektoj por heterogena kompono <cubical-composition-classifier>

En la kungluita antaŭfaska kategorio $cal(G)$ de @cubical-renaming-gluing, skribu $L=(-)^I$ por intervala eksponentado kaj $Q$ por ĝia dekstra adjunkto. La adjunkcio estas la ekstera kategoria adjunkcio. Fiksu objekton $U$ de montrataj tipkodoj kaj familion de atestitaj terminoj super ĝi. Kodo donas suban sintaksan tipon. Atestita termino donas sintaksan terminekvivalentklason kaj ĝian ateston. Supozu, ke la intervalo, la objekto de originaj CCHM-facoj kaj la fibroj de ĉi tiu termfamilio estas malgrandaj en elektita ĉirkaŭa antaŭfaska universo $V$. Uzu $V$ fermitan sub la dependaj sumoj, produktoj kaj egaligiloj sube. La grandlimo rilatas al la donita familio. Ĝi ne donas malgrandecon de arbitraj atestfamilioj aŭ de ĉiuj neŭtralaj kodoj. @licata-orton-pitts-spitters

Ĉe linio $p:I arrow U$, nomu la suban tipon $A_i$ kaj la atestitan termtipon $D_i$. Skatolo $b in Box(p)$ havas originan facon $phi$, flankon $u_i^(star)$ de atestitaj terminoj de $D_i$ sur $[phi]$, kaj komencon $a_0^(star):D_0$. La flanko ĉe nulo kaj la komenco devas egali kiel atestitaj datumoj sur $[phi]$. La faco apartenas al la bazo, do ĝi ne dependas de la komponada dimensio. Forgesante la atestojn oni ricevas la krudan CCHM-terminon
$ kan^(i) A_i [phi mapsto u_i] a_0 . $
La malsuprenira teoremo de @cubical-dependent-descent donas la flankon postulatan de la sintaksa regulo, ankaŭ kiam ĝi estas malplena. En la kungluado la krudaj operacioj fontas el la sintaksa komponanto. En renoma stadio $J$ legas la subajn datumojn kun la samaj anstataŭigaj leĝoj. @cchm

$K(p)$ estas la dependa produkto super $b in Box(p)$. Ĉiu faktoro konsistas el atestoj de la preciza supra kruda termino ĉe $A_1$, postulante ke ilia limigo al $[phi]$ egalu al la donita $u_1^(star)$. La CCHM-randleĝo donas la saman termoklason sur la faco, do tiu estas egaleco de atestoj de la sama klaso. La skatolaj kondiĉoj kaj la kruda rezulto komutas kun levita anstataŭigo. Tiel ili donas familion $q:K arrow U^I$. Elemento de $K(p)$ elektas rezultojn nature por ĉiuj skatoloj ĉe la nuna stadio kaj ĝiaj pliaj limigoj. Sur plena faco la egaleco postulas la donitan supran ateston de la flanko. Malplena amplekso ne havas aldonan ekvacion. La skatola familio kaj $K$ estas malgrandaj pro la supozitaj limoj kaj fermaĵoj.

*Propono.* Estas klasifikilo $p_(kan):U_(kan) arrow U$. Por ĉiu parametra objekto $X$ kaj mapo $a:X arrow U$, levoj de $a$ al $U_(kan)$ nature unu-al-unu respondas al sekcioj de $K$ retrotirita laŭ $a^I:X^I arrow U^I$. La ĝenerala familio super la klasifikilo do havas elektitan heterogenan komponon laŭ ĉiuj siaj linioj.

*Pruvo.* Uzu la unuon $eta_U:U arrow Q(U^I)$ por difini
$ U_(kan) = U times_(Q(U^I)) Q K . $
Se $k:U^I arrow V$ klasifikas $q$ kun universala familio $tilde(V) arrow V$, la konservo de retrotiraĵoj fare de $Q$ montras ke ĉi tio estas la retrotiraĵo de $Q tilde(V) arrow Q V$ laŭ la transponita $k$. Malgrandeco estas bezonata por klasifiki $K$ per $V$. La ĉirkaŭa retrotiraĵo ne bezonas aserton ke $Q$ mem konservas malgrandecon.

Levo super $a$ estas mapo $b:X arrow Q K$ kun $(Q q)b=eta_U a$. Per transpono ĝi estas $tilde(b):X^I arrow K$ kun $q tilde(b)=a^I$, ĝuste sekcio de la retrotirita familio. La du konstruoj estas inversaj per la adjunkcio. Reindeksado laŭ $sigma:Y arrow X$ antaŭkunmetas la sekcion kun $sigma^I$. La identa levo super $p_(kan)$ donas sekcion super $U_(kan)^I$. Apliki ĝin al linio kaj skatolo donas la elektitan komponon kun la plenfaca egaleco. Oni uzas transponon de eksteraj mapoj. $square$ @licata-orton-pitts-spitters @sterling-angiuli

Se la donitaj atestfibroj estas unuopaj sur la sintaksa malferma parto, tiam $q$ tie estas izomorfio. Ĉiu kruda skatolo havas unikan rezultan ateston kaj la randa egaleco estas inter unikaj atestoj. Limigo al la malferma parto estas bazŝanĝo al subfina objekto kaj komutas kun la dependaj produktoj kaj egaligiloj de $K$. La eksplicita kungluita dekstra adjunkto de @cubical-renaming-gluing limiĝas al $Q_C$ sur la sintaksa flanko. La difina retrotiraĵo do igas ankaŭ la sintaksan komponanton de $p_(kan)$ izomorfio.

La konstruo klasifikas koherajn elektojn por la preciza heterogena skatoloperacio. Por sendi ĉiujn normaligajn strukturojn al $U_(kan)$ ankoraŭ necesas konstrui kodojn el arbitra tipita sintakso kaj kontroli kongruon de iliaj atestoperacioj.
