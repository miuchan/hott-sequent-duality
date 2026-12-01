#import "../../math/notation.typ": kan, Path, refl

== Komponado sub dependaj kadroj <cubical-dependent-composition-frames>

La reguloj por dependa produto kaj sumo transdonas tutan plenigilon en la fontotipo al la komponado en la celotipo. Por vojoj la finpunktaj ekvacioj aldonas flankojn al la komponado en la membro-familio. La jena kalkulo precizigas la datumojn bezonatajn por kompari tiujn regulojn antaŭ kaj post ŝanĝo de atestanto. @cubical-dependent-witnesses @cchm

*Lemo (komparo ĉe ĉiuj levitaj enigoj).* Por du aroj de atestantaj datumoj de dependa produto aŭ sumo, supozu ke la koercio de la fontotipo konservas komponadon de respondaj kestoj. Supozu ke la koercioj de la celotipo faras same super ĉiu paro de argumentoj rilatigitaj per la fontotipa koercio, en ĉiu reindeksita kunteksto. Por du vojfamilioj supozu ke la koercioj en la membro-familio konservas komponadon kaj portas la du deklaritajn finpunktojn al iliaj respektivaj ekvivalentoj. Ĉiuj koercioj komutu kun restrikto kaj kun instancigo en la dependa familio. Tiam la induktitaj koercioj por produkto, sumo kaj vojo konservas la ekzaktajn regulojn de komponado post ĉiu baza substituo, inkluzive de substituoj kiuj identigas dimensiojn aŭ anstataŭigas dimension per konekto.

*Pruvo.* Antaŭa plenigilo ĉe $r$ estas komponado laŭ nova dimensio $j$, kun la origina linio reindeksita per $i:=r and j$ kaj kun la aldona flanko $(r=0) mapsto a_0$. Sub baza substituo $rho$, tenu $r,j$ novaj. Ambaŭ ordoj de reindeksado laŭ la konekto kaj levado de $rho$ sendas la originajn bazajn variablojn per $rho$ kaj la originan komponan dimension al $r and j$. Ili sendas la originan amplekson al $phi[rho]$ kaj fiksas la aldonitan amplekson $(r=0)$. Per natureco la levita fontotipa koercio portas la pligrandigitajn komencon kaj flankon al iliaj respektivaj ekvivalentoj. Ĝia komponada ekvacio por tiu kesto identigas la tutan plenigilon. Por retroa plenigilo faru la saman kalkulon post la anstataŭigo de $i$ per $not i$ en la linio, poste substituu $r:=not i$ en la plenigilo. Ambaŭ substituoj komutas kun la levita baza mapo.

Por sumo uzu la identigitajn antaŭajn plenigilojn kiel rilatigitajn argumentojn de la du celotipaj linioj. La duaj projekcioj de la origina kesto havas respondajn komencajn kaj flankajn atestantojn sur tiuj linioj. La koercia ekvacio en la celotipo identigas iliajn komponaĵojn, kaj la fontotipa ekvacio identigas la unuajn projekciojn. Por produto transportu arbitran supran argumenton reen per la inversa fontotipa koercio kaj prenu la du respondajn retroajn plenigilojn kun malplena flanko. Apliki la du funkciajn kestojn laŭ tiuj linioj donas respondajn komencajn kaj flankajn atestantojn. La koercia ekvacio en la celotipo identigas la rezultojn ĉe tiu argumento post ĉiu restrikto. Por vojo tenu ĝian dimension $r$ nova, taksu la keston tie kaj aldonu la du finpunktajn flankojn sur $(r=0)$ kaj $(r=1)$. Sur la interkovroj kun la origina flanko ili kongruas per la vojaj ekvacioj. La koercio en la membro-familio konservas tiujn flankojn kaj la komencon, do ankaŭ la komponaĵon en la nova dimensio. Abstrakti laŭ tiu dimensio donas la postulatan vojan komparon. La samaj kalkuloj validas kiam la restriktita amplekso pleniĝas, ĉar tiam la komponado liveras ĝuste la supran flankon. $square$

*Propozicio (dependeco de la interno).* En la kuba antaŭfaska modelo de CCHM ekzistas du elektoj de komponado sur la sama malgranda portanto kiuj kongruas ĉe ĉiuj kestoj kun malplena flanko. Iliaj konektaj plenigiloj por unu tia kesto havas samajn valorojn ĉe ambaŭ finpunktoj. En fiksa dependa familio tiuj plenigiloj donas malsamajn duajn komponantojn por suma komponado kaj malsamajn valorojn por produkta komponado. La du elektoj ankaŭ donas malsamajn komponaĵojn de la sama refleksiva komenca valoro en konstanta vojotipo kun samaj deklaritaj finpunktoj.

*Pruvo.* Skribu $C_0$ por la kubo sen dimensioj kaj $C_1$ por la libera unudimensia kubo. La valoro de la kuba antaŭfasko $E$ ĉe kubo $K$ estas la aro de funkcioj $a:{e:C_1 arrow K} arrow {0,1}$ kiuj nuliĝas ĉe sondiloj faktorantaj tra $C_0$. Restrikto antaŭkomponas sur sondiloj. Tial $E(C_0)$ havas unu solan elementon. Skribu $z$ por la nula sekcio. Prenu $ell in {0,1}$. Difinu la supran rezulton de komponado en $E$ por kesto super $K$ kun amplekso $phi$, flanko $u$ kaj komenco $a_0$ jene ĉe ĉiu sondilo $e:C_1 arrow K$.
$
  cases(
    u_1(e) & "se" phi[e]=1,
    a_0(e) & "se" phi[e]=0,
    ell & "alie",
  ).
$
Ĉi tie $u_1(e)$ estas la etikedo ĉe la identa sondilo de la supra flanko restriktita laŭ $e$, kiu ekzistas kiam $phi[e]=1$. Sur konstanta sondilo la amplekso estas nula aŭ plena. En la plena kazo la restriktita flanko faktoras tra la koncerna vertico, do ĝia etikedo estas nulo. La nula kazo ankaŭ donas nulon. La rezulto do estas en $E(K)$. Reindeksado laŭ $rho:L arrow K$ faras la saman teston kaj elektas la saman valoron ĉe $rho e$ por ĉiu sondilo $e:C_1 arrow L$. Kiam $phi$ estas plena, ĉiuj etikedoj kongruas kun tiuj de la supra flanko, do la tuta supra flanko estas la rezulto. Tio kontrolas la Difinon 13 de CCHM kaj donas du malgrandajn fibrantajn tipojn $E_ell$ kun la sama portanto, allaseblajn en la semantika universo per Difino 18. Ĉe nula amplekso ambaŭ liveras la komencon ĉe ĉiu sondilo. @cchm

Por la kesto kun malplena flanko kaj komenco $z$ en la konstanta tipo $E_ell$, la konekta plenigilo ĉe $r$ estas
$
  F_ell(r)=kan^(j) E_ell[(r=0) mapsto z]z.
$
Ĉe $r=0$ la amplekso estas plena kaj ĉe $r=1$ ĝi nuliĝas, do ambaŭ finpunktoj estas $z$. Ĉe la identa sondilo de $C_1$ la amplekso estas propra kaj nenula, do la etikedo estas $ell$. Ankaŭ ĉe la inversiga sondilo ĝi estas propra kaj nenula, ĉar tie ĝia reindeksado estas $(r=1)$.

Difinu fiksan familion $B$ super la portanto $E$. Ĝia fibro ĉe $x:E(K)$ estas la aro de funkcioj de verticoj $v:C_0 arrow K$ al ${0,1}$, kun restrikto per antaŭkomponado sur verticoj. Por kompona kesto super linio $x$ kaj kun amplekso $phi$, elektu la supran flankon ĉe vertico $v$ kun $phi[v]=1$. Alie aldonu module du al la komenca etikedo ĉe $v$ la etikedon ĉe la identa sondilo de la linio ricevita el $x$ fiksante ĉiujn dimensiojn laŭ $v$ krom tiu de komponado. Post ĉiu restrikto la regulo uzas la samajn vizaĝon kaj linion ĉe la kunmetita vertico. Se $phi$ estas plena, la rezulto estas ĝuste la supra flanko. Do $B$ havas la bezonatan dependan komponadon por ambaŭ elektoj sur $E$. Ĝia nula sekcio estas valida komenco por dependa funkcio, ĉar la sekcio komutas kun restrikto.

Komponu en $Sigma_(x:E_ell) B(x)$ ĉe $C_0$ kun malplena flanko kaj komenco $(z,0)$. La fontotipa komponaĵo estas $z$. Per la ekzakta suma formulo la dua kesto estas super $F_ell$ kaj havas komencon $0$, donante duan komponanton $ell$. Por $Pi_(x:E_ell) B(x)$ prenu la nulan sekcion kiel komencon. Taksu ĝian komponaĵon kun malplena flanko ĉe la sola supra argumento $z$. La fontotipa linio estas konstanta, do la retroa plenigilo de CCHM §4.5 estas $F_ell(not i)$, kies etikedo ĉe la identa sondilo estas la antaŭa etikedo $ell$ ĉe la inversiga sondilo. La celotipa kesto uzas tiun linion kun komenca valoro $0$, do ĝi redonas $ell$.

Por $Path_(E_ell)(z,z)$ prenu la komencon $refl_z$. La voja regulo de komponado en nova dimensio $r$ donas la korpon
$
  kan^(i) E_ell[((r=0) or (r=1)) mapsto z]z.
$
La finpunktaj branĉoj estas disaj kaj iliaj malsupraj valoroj egalas al la komenca vojkorpo. Taksado ĉe ĉiu finpunkto plenigas la amplekson kaj liveras $z$. Ĉe la identa sondilo la amplekso estas propra kaj nenula. En la vizaĝa krado de CCHM la du malsamaj finpunktaj generiloj estas disaj kaj ilia kunigo restas propra, ĉar neniu el la klaŭzoj estas la malplena asigno. La rezulta vojo do havas etikedon $ell$ ĉe tiu sondilo. La du vojoj diferencas malgraŭ samaj finpunktoj kaj sama refleksiva komenca valoro. $square$ @cchm

La ekzemplo koncernas anstataŭigon de komponadaj datumoj per atestantoj pri la solaj finpunktoj en ekzakta konvertado aŭ en kompilado de dependa kadro. La originaj reguloj uzas la elektitajn operaciojn sur la indikitaj levitaj kestoj, kiel en la lemo.
