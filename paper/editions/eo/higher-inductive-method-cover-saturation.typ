#let colim = math.op("colim", limits: true)

== Saturigo de metodkovroj kun malalta kunfineco <hit-method-cover-saturation>

Uzu la branĉajn metodblokojn de @hit-branching-method-blocks, kun komuna kontinueca baro $kappa$. Estu $(I_lambda)$ malgranda nemalplena direktita familio de malsupraj idealoj kovranta $I$. Ĉi tie necesas ordinara direktiteco. Fiksu komencan idealon enhavatan en ĉiu $I_lambda$ kaj skribu $cal(C)_0$ por ĝia kategorio de modeloj. Skribu $U_lambda$ por limigo al ĝi kaj $L_lambda$ por la responda liberetenda maldekstra adjunkto. Uzu la malgrandajn kolimojn de la idealkategorioj donitajn de la universalaj modeloj sub donitaj diagramoj. Ni priskribas kompletigon uzantan nur ĉi tiujn lokajn idealkategoriojn.

*Teoremo.* Kongruaj striktaj mapoj $X_lambda arrow X_mu|_(I_lambda)$ laŭ la kovro havas universalan mapon en familion akiritan per limigo de unu tuta modelo sur $I$. Tiu tuta modelo estas akirita per $kappa$ raŭndoj de portanto-enigo kaj loka libera fermo, jene. Komenci per la lokaj komencaj modeloj, aŭ iliaj liberaj etendoj sub komuna donita modelo, donas la intrinsekan komencan aŭ liberan modelon sur $I$. La konstruo validas ĉe malalta kunfineco, inkluzive kiam postulata metodologia tabelo uzas erojn akumulitajn tra la tuta origina kovro.

=== Unu raŭndo de portanto-enigo

Por familio $X$ kun ĉi tiuj kunligaj mapoj, metu
$
  C(X)=colim_lambda U_lambda X_lambda .
$
Ĉi tiu kolimo estas en la komuna komenca kategorio, kun ĝiaj realaj operacioj. Skribu $a_lambda$ por ĝia kokonuso. En la kategorio de la idealo $I_lambda$ prenu la puŝkvadraton
$
  G(X)_lambda
    = X_lambda union_(L_lambda U_lambda X_lambda) L_lambda C(X).
$
La mapoj estas la adjunkcia kontraŭunuo kaj la libera bildo de $a_lambda$. La unuo $i_lambda:X_lambda arrow G(X)_lambda$ retenas la donitan lokan modelon kiel striktan enigon. La alia kruro donas suban enigon $b_lambda:C(X) arrow U_lambda G(X)_lambda$. Ili plenumas
$
  b_lambda a_lambda = U_lambda i_lambda .
$
Tiel la malnovaj operacioj kaj ĉiuj destinitaj flankaj ekvacioj estas respektataj, kun precize la identigoj devigitaj de la puŝkvadrato. La loka libera modelo havas siajn operaciojn sur realaj argumentoj formitaj el la enigitaj datumoj.

Se $lambda<=mu$, la malnova kunliga mapo sekvata de la unuo en $G(X)_mu$ kaj la enigo en $G(X)_mu$ kongruas sur la komuna portanta mapo de $X_lambda$. La puŝkvadrato donas la postulatan striktan kunligan mapon por $G(X)$, kaj ĝi konservas la enigon. Unikeco donas la komponajn ekvaciojn. La sama puŝkvadrata argumento faras la konstruon funktora en familioj.

Por ajna tuta celo, kongrua familio de striktaj mapoj el $X$ donas unu mapon el $C(X)$ al ĝiaj komencaj datumoj. Tio kaj la originaj lokaj mapoj donas unikan kongruan familion el $G(X)$. Inverse, kongrua etendo de la originaj mapoj al $G(X)$ devas sendi ĉiun enigon al la sama mapo sur $C(X)$. Iliaj bildoj kongruas laŭ la kunligaj mapoj kaj la familio estas direktita. Sur ĉiu malnova kokonusa kruro ĝi estas devigita per la unua ekvacio, do estas la mapo ĵus konstruita. Tial unu raŭndo havas la deklaritajn etendon kaj unikecon al tutaj celoj.

=== Stabiligo kaj gluado

Komencu per $X^0=X$, uzu $G$ ĉe ĉiu sekva stadio, kaj prenu punktajn kolimojn en la lokaj modelkategorioj ĉe limoj. La kunligaj mapoj ĉe limo uzas la universalajn mapojn de la antaŭaj stadioj en la respondan limigitan celkolimon. Iliaj ekvacioj sekvas sur ĉiuj kolimaj kruroj. Precipe ĉi tiu paŝo nur postulas, ke la lokaj kolimoj ekzistu. Ĉe la fina stadio $kappa$ la lokaj limigoj al la komenca kategorio kreas la kolimojn, ĉar la ordonombro de antaŭaj raŭndoj estas $kappa$-filtrita.

Skribu $C^xi=C(X^xi)$, kaj uzu $a^xi_lambda,b^xi_lambda$ por la kokonuso kaj enigo ĉe raŭndo $xi$. La komunaj enigoj donas identecon de mapoj el $C^xi$:
$
  a^(xi+1)_lambda b^xi_lambda = C(i^xi).
$
Efektive, la maldekstra flanko estas sendependa de $lambda$ per la kunligaj mapoj de la nova familio. Sur la malnova kokonusa kruro ĉe ĉiu $mu$ ĝi estas la sekva kokonuso aplikita al la loka unuo, per la unua ekvacio. Tio pruvas la identecon. La enigoj estas kongruaj kun pliaj raŭndoj. Por $xi<eta$, portu enigon tra la portanto de $X^eta_lambda$ kaj poste ĝia unuo. Apliko de $b^eta_lambda a^eta_lambda=U_lambda i^eta_lambda$ kaj la montrita identeco montras, ke tio egalas al rekta enigo de la bildo de $C^xi$ en $C^eta$.

La kolimo de la $C^xi$ por $xi<kappa$ estas $C(X^kappa)$, ĉar la du kolimoj komutas kaj la lokaj limigoj komputas la finan filtritan kolimon. La kongruaj enigoj donas mapon de tiu komuna objekto al ĉiu fina loka portanto. Ĝi estas inversa al la fina kokonusa kruro. Sur ĉiu pli frua loka portanto unu kunmetaĵo estas la idento per la unua ekvacio. Sur ĉiu $C^xi$ la alia kunmetaĵo estas la idento en la kolimon per la montrita identeco. Tiuj kruroj detektas ambaŭ ekvaciojn. Sekve ĉiu fina kunliga mapo estas izomorfio sur la komunaj portantaj datumoj. Ĝi estas strikta izomorfio ankaŭ sur la lokaj metodoj. Induktu laŭ iliaj deklaritaj dependecoj, uzante ke la arioj kaj preskribitaj valoroj portas pli fruajn izomorfiojn al izomorfioj. Transportu al la komuna portanto uzante ĉi tiujn realajn izomorfiojn. La lokaj metodoj nun kongruas precize sur siaj interkovroj, do ili gluiĝas al unu tuta modelo per @hit-branching-method-blocks.

La etenda eco de ĉiu raŭndo kaj la limaj universalaj ecoj donas precize la mapojn de la komenca familio en ajnan tutan celon. Por lokaj komencaj modeloj la komencaj kongruaj mapoj estas unikaj. Por lokaj liberaj modeloj sub komuna preskribita modelo ili estas unikaj inter mapoj sub tiu modelo. Do la gluita rezulto estas la intrinseka komenca aŭ libera modelo. La konstruo faras la aldonan metodfermon sur ĉiu reala idealo antaŭ gluado. La komparo por normaligitaj anstataŭigoj de @hit-branching-method-blocks validas por ĉi tiu fina modelo. $square$

=== Kalkulebla tabelo post portanto-kunaĵo

Ĉe fina bazo uzu unu portantan specon. Inkludu kalkuleblan tabelmetodon $sigma$ en ĉiu idealo de direktita kovro, kune kun finie multaj sendependaj punktdeklaroj $a_n$ en ĉiu stadio. En la komuna komenca kategorio retenu la elektitajn portantajn komponojn kaj lasu $sigma$ al la idealoj. La suba kolimo en la komenca kategorio de la lokaj komencaj modeloj mapas al la konstanta antaŭfasko de finiaj subaroj de la naturaj nombroj. Efektive ĉiu loka modelo mapas al la subaroj de sia propra finia listo de punktetikedoj kun $sigma$ interpretata per kunaĵo, poste al finiaj subaroj post limigo al la komenca kategorio. Ĉi tiuj mapoj kongruas kun la kunligaj mapoj. Iliaj kunmetaĵoj en la tutan potencaran modelon estas striktaj sur ĉiu loka idealo kaj do kongruas per komenceco. La inkludoj de finiaj subaroj estas monomorfiaj. La elektitaj portantaj komponoj en ĉi tiuj konstantaj antaŭfaskoj retenas la ĉapon.

En la tuta modelo interpretu la $a_n$ per iliaj unuelementaj aroj kaj $sigma$ per kunaĵo en la tuta potencaro. La eligo de $sigma$ sur la tuta tabelo de punktetikedoj tiam mapas al la aro de ĉiuj naturaj nombroj. Ĝi ne povas esti en la bildo de la unua portanta kolimo, kiu mapas tra finiaj subaroj. En la unua eniga raŭndo ĉiu loka modelo ricevanta la komunan portanton havas la tutan tabelon de enigitaj punktoj, kaj sia propra $sigma$ donas valoron sur tiu tabelo. La postaj kongruekvacioj donas la valoron en la gluita modelo. Tio izolas mankantan metodaplikon eĉ kiam la unua portanta kolimo jam havas ĉiujn komunajn komencajn operaciojn.
