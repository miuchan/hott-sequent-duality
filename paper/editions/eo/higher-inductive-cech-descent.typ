#import "../../math/notation.typ": Fun, Idmap, Map

#let Alg = math.op("Alg")

== Kohera deveno sur Čech-nervo <hit-coherent-cech-descent>

La striktaj identigoj de @hit-effective-descent estas datumoj en kategorio de antaŭfaskaj algebroj. La homotopie koheraj algebroj de @hit-infinity-models devenas kun ĉiuj niveloj de kohereco. Ĉe lokalizoj de kubaj portantoj, aparte necesas kontroli devenon kun striktaj datumoj kaj komparon kun limo de jam lokalizitaj kategorioj.

=== Deveno en la toposa semantiko

Estu $cal(E)$ Grothendieck-a $(infinity,1)$-toposo kaj $Xi$ bonforma Kaposi–Kovács-signaturo kun eksteraj parametroj en $cal(E)_B$. Uzu la familian semantikon sen fiksa grandecbaro de @hit-infinity-models. Por mapo $T arrow B$ skribu $Xi_T$ por la retirita signaturo. Por efika epimorfio $v:B' arrow B$, estu $B^[n]$ la $(n+1)$-obla produto de $B'$ super $B$. La projekcioj kaj ripetoj formas ĝian Čech-nervon.

*Teoremo.* La kanona komparo estas ekvivalento de $(infinity,1)$-kategorioj,
$
  Alg_Xi(B) ≃ lim_([n] in Delta) Alg_(Xi_(B^[n]))(B^[n]).
$
Ĝi konservas la prefiksajn projekciojn. La derivita sekcispaco de montrata algebra mapo estas la totaligo de ĝiaj lokaj sekcispacoj. Precipe tio validas por la homotopie komenca algebro kaj ĝiaj sekciaj punktoj. La algebra komparo ankaŭ validas por ajna malgranda kolima diagramo de eksteraj parametraj objektoj kun kolimo $B$, uzante la limon super la kontraŭa indeksa kategorio.

*Pruvo.* Por akumulita ekstera kunteksto $C arrow B$ de deklaro, ĝia limigo ĉe $B^[n]$ estas $C_n=C times_B B^[n]$. Kolimoj en la toposo estas universalaj, do $C$ estas la kolimo de la simplicia diagramo de la $C_n$. Teoremo 6.1.3.9 kaj Propozicio 6.1.3.10 de Lurie diras ke la kontraŭvaria tranĉofunktoro sendas tiajn kolimojn al limoj. Laŭ Propozicio 5.5.3.13 la limoj de prezenteblaj kategorioj kun maldekstre adjungitaj funktoroj estas kalkulataj en $(infinity,1)$-kategorioj. Do
$
  cal(E)_C ≃ lim_([n] in Delta) cal(E)_(C_n).
$
Tio validas ankaŭ por la limigo de ajna malgranda bazkolima diagramo. @lurie-higher-topos

Procedu laŭ la deklaroj. La malplena prefikso havas la finan algebra kategorion. Por nova deklaro la algebra kategorio estas la retrotiraĵo de la prefiksa kategorio kaj la etenda diagramkategorio super la diagramkategorio de randdatumoj, kiel en @hit-infinity-models. La du diagramkategorioj estas formitaj el la tranĉoj per diagramformoj, retrotiraĵo kiu fiksas la identon en sekcia diagramo, aŭ limigo al ekvivalenta eĝo en koda identigo. La konstruo $Fun(K,-)$ konservas limojn. Ankaŭ la limigo al ekvivalentaj eĝoj komutas, ĉar la tranĉa komparo estas ekvivalento kaj ekvivalentoj en limo de kategorioj estas detektataj per la projekcioj. Do ambaŭ diagramkategorioj havas devenon. La randfunktoro komutas kun reindeksado: aplikado de kodo kaj malgranda identeco uzas retrotiraĵojn, fiksaj eksteraj produktoj uzas Beck–Chevalley, kaj la vojoliminoj uzas la relativajn kuntirojn de la tranĉa interpreto. Ĝiaj lokaj funktoroj estas do ĝiaj komponantoj ĉe la kovraj gradoj. Totaligo komutas kun retrotiraĵo de kategorioj kaj donas la komparon ĉe la nova deklaro el tiu ĉe la prefikso. Tio ankaŭ donas kongruecon kun la forgeso al ĉiu prefikso.

En limo de kategorioj la mapspaco inter du donitaj objektoj estas la limo de la respondaj mapspacoj, inkluzive de transiroj el iliaj devenaj datumoj. Tio sekvas per preno de la fibro de la sagokategorio ĉe la du finpunktoj, ĉar $Fun([1],-)$ kaj fibroj konservas limojn. Por montrata mapo $p:E arrow A$, apliku al $Map(A,E)$ kaj $Map(A,A)$, poste prenu la homotopian fibron de kunmeto kun $p$ ĉe $Idmap_A$. La totaligo konservas la komutajn triangulojn kaj iliajn pli altajn koherecojn. Por komenca algebro la retiroj restas komencaj laŭ @hit-infinity-models. Strikta sekcia anstataŭigo ĉe enigo, kie oni uzas reprezentanton, estas kunmeto kun la enigo. Kunmeto kaj idento komutas kun la komparo, do ankaŭ la takso de la sekcio devenas. $square$ @kaposi-kovacs-hiits

=== La kuba komparo kaj ĝia amplekso

Supozu ke $v:B' arrow B$ havas sekcion $s$ kiel mapo de kubaj antaŭfaskoj kaj ke la signaturo havas kongruajn kontrolitajn reindeksadojn laŭ la aldonita Čech-diagramo kaj la disigaj mapoj. En grado $n$, antaŭmetu $s(b)$ al opo de levoj de $b$ por la plia degenero. Ĝi kontentigas la disigajn identecojn kun forigo kaj ripeto per $v s=Idmap_B$. La aldonita Čech-diagramo do estas disigita. Laŭ Lurie, Lemo 6.1.3.16, disigita aldonita simplicia diagramo estas absoluta kolima diagramo. Ĝia bildo sub la kontraŭvaria funktoro de lokalizitaj kubaj algebraj kategorioj estas lima diagramo. Tio pruvas la koheran Čech-komparon por tiuj algebroj ĉe disigitaj kovroj. La sekcispaca komparo sekvas per preno de mapspacaj fibroj kiel supre. Sen identigo de la lokaj komencaj modeloj kun la retirita tutmonda modelo, la lokaj sekcispacoj en ĉi tiu aserto estas super la retiro de la efektiva celo de $p$. @lurie-higher-topos

La responda komparo sur ĉiuj lokalizitaj kubaj portantoj povas fiaski por nendisigita punkte surĵeta unuforma fibrado. Uzu la portanto-mapon $q:X arrow B$ de @hit-derived-descent. Ĝi estas ekster $V_B$, kaj la ordinara portanta homotopia kvociento detektas, ke ĝi restas neekvivalento en $cal(P)_B[V_B^(-1)]$. Ĉiu Čech-ero projekcias al $B'$, kie $v^*q$ jam estas portanta homotopia ekvivalento. Retiro konservas la intervalajn homotopiojn, do la bildo de $q$ estas ekvivalento en ĉiu grado de la totaligo. Tial la komparo ĉe portantoj ne reflektas ekvivalentojn. Tio estas ekzemplo pri portantoj. Ĝi montras la bezonon kontroli la malfortajn ekvivalentojn ĉe paŝo el la lokalizo kun devenaj datumoj de @hit-derived-descent al Čech-limo de ordinaraj lokalizoj.
