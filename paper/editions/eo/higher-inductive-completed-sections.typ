#import "../../math/notation.typ": Fun, Idmap, Map

== Montrataj sekcioj en la Čech-kompletigo <hit-completed-sections>

Konservu la siton, la lokalizitan algebran antaŭfaskon $cal(L)$ kaj la Čech-kompletigon $cal(L)^(upright("sh"))$ de @hit-cover-local-repair. Skribu $J$ por ĝia unuo kaj $a$ por spacvalora faskigo. Por originaj objektoj $A,E$ super $B$, estu $M_(A,E) arrow h_B$ la spacvalora antaŭfaska familio kies fibro ĉe $u:T arrow B$ estas $Map_(cal(L)(T))(u^*A,u^*E)$. Ĉi tie $h_B$ estas la reprezenta antaŭfasko de $B$. Por origina montrata mapo $p:E arrow A$, estu $S_p arrow h_B$ la familio kies fibro ĉe $u$ estas la spaco de sekcioj de $u^*p$ en $cal(L)(T)$, kun la komuta triangulo inkluzivita en la datumoj.

=== Kalkulado de mapspacoj kaj sekcioj

*Teoremo.* La mapspacoj kaj montrataj sekcispacoj en la kompletigo por la indikitaj originaj objektoj kaj mapoj estas la fibroj de la relativaj faskigoj
$
  a M_(A,E) arrow a h_B,
  quad
  a S_p arrow a h_B.
$
Ĉe $B$ prenu la fibrojn super ĝia identa punkto. Ĉiu objekto de la kompletigo estas loke ekvivalenta al la bildo de origina objekto. La strikta sekcio kaj ĝiaj tranĉtaksoj de @hit-cubical-derived-sections donas la samajn punktojn sub la relativa faskiga formulo.

*Pruvo.* Kun la kompleta Segal-prezento $X$ de $cal(L)$, la familio $M_(A,E)$ estas $h_B times_(X_0 times X_0) X_1$, kie la du finpunktoj super $h_B$ estas $A$ kaj $E$. Apliki la maldekstre ekzaktan funktoron $a$ donas la saman priskribon por $a X$, uzante la faskigitan reprezentanton. Por $p$ unue formu la mapon el $M_(A,E)$ al $M_(A,A)$ per kunmeto. Tiu mapo venas de levado de paroj de mallongaj eĝoj al $X_2$ per la Segal-ekvivalento kaj poste preno de la longa eĝo. Post apliko de $a$, la levado ankoraŭ estas Segal-ekvivalento kaj la longa eĝo donas kunmeton en $a X$. La fibro ĉe la idento super $h_B$ donas $S_p$. Ĉi tiu finia limo komutas kun $a$, kio donas la sekcian formulon. Strikta sekcio uzas sian originan komutan triangulon. La relativa portanta funktoro de @hit-cubical-derived-sections induktas funktoron inter la kompletigoj per ilia universala eco. En la portanta kompletigo takso ĉe origina enigo estas kunmeto kun la bildo de la enigo. Ĝi komutas kun $J$ kaj do sendas la striktan punkton al la bildo de ĝia eksplicita tranĉo. @lurie-higher-topos

Por loka reprezentado prenu la antaŭfaskan bildon $I subset.eq a X_0$ de la unuo $X_0 arrow a X_0$, rigardante ankaŭ la celon kiel antaŭfaskon. Faskigo konservas bildojn kaj la faskigo de la unuo estas ekvivalento. Do $a I ≃ a X_0$. Retiru $I$ laŭ formala objekto $h_B arrow a X_0$. La rezulto estas kribrilo sur $B$ kies faskigo estas $a h_B$, ĉar $a$ konservas tiun retrotiraĵon. Per Lemo 6.2.2.16 de Lurie ĝi estas kovra kribrilo, do enhavas elektitan kovron. Sur tiu kovro la objekto apartenas al la antaŭfaska bildo, kio signifas ke ĝi estas en la komponanto de origina objekto. En grado nul de kompleta Segal-spaco tia vojo estas ekvivalento de objektoj. Tio donas la lokan reprezentadon. $square$ @lurie-higher-topos

=== Komencaj algebroj post kompletigo

*Teoremo.* Supozu ke la elektitaj striktaj komencaj algebroj $H_B$ havas koherajn komparojn $c_v:H_T arrow v^*H_B$ por la sitaj sagoj $v:T arrow B$ kaj ke ĉiu $c_v$ apartenas al $W_T^(upright("loc"))$. Ĉi tie kohereco estas la identa kaj kunmeta leĝo de la komparoj sub la kanonaj identigoj de sinsekvaj retiroj. Tiam $J H_B$ estas komenca en $cal(L)^(upright("sh"))(B)$. Por ĉiu montrata mapo al ĝi, inkluzive de mapo reprezentita nur en la kompletigo, la derivita sekcispaco estas kuntiriebla.

*Pruvo.* La bildoj de la $c_v$ estas ekvivalentoj laŭ @hit-cover-local-repair. Kun ilia kunmeta kohereco la objektoj $J H_B$ do determinas sekcion de la kompletigita kategoria antaŭfasko. Ĉe ĉiu $B$, sendu originan algebron $D$ al la sago $J(H_B arrow D)$ donita de strikta komenceco. Malforta ekvivalento inter originaj algebroj mapas al ekvivalento de sagoj, ĉar ĝiaj du finpunktaj mapoj estas ekvivalentoj. La konstruo do donas funktoron $cal(L)(B) arrow Fun([1],cal(L)^(upright("sh"))(B))$. La komparo laŭ $v$ estas la kvadrato kun fonta eĝo $J c_v$ kaj cela eĝo la reindeksa identigo. La kvadrato komutas per unikeco el la strikta komenca algebro super $T$. Tiuj kvadratoj kunmetiĝas laŭ la leĝo por $c_v$, do la funktoroj formas naturan mapon de antaŭfaskoj.

La sagokategoria antaŭfasko de la kompletigo estas stako, ĉar $Fun([1],-)$ konservas limojn. La natura mapo do etendiĝas laŭ $J$ per la universala eco de la kompletigo. Ĝia fonta finpunkto estas la konstanta funktoro ĉe la kohera sekcio $J H$, kaj ĝia cela finpunkto estas la idento. Tiuj identigoj sekvas per apliko de la sama universala eco al la finpunktoj, kongrue kun iliaj limigoj al $cal(L)$. La etendo do estas natura transformo de tiu konstanta funktoro al la idento. Ĝia komponanto ĉe $J H_B$ estas homotopia al la idento, ĉar ĉe la origina algebro $H_B$ la unika komenca endomorfio estas la idento. Natureco kuntiras ĉiun mapspacon el $J H_B$ al la responda komponanto de tiu transformo. Tio pruvas komencecon kaj la rezulton pri sekcispacoj per preno de homotopiaj fibroj. Por montroj kaj taksoj donitaj de originaj termoj, la antaŭa komparo konservas la striktan sekcian punkton. Por montro en la kompletigo la rezulto donas derivitan sekcion. $square$

Precipe la hipotezo validas sur sito de kongruaj kontrolitaj ŝanĝoj laŭ la levprofiloj de @hit-terminal-lift-profile aŭ @hit-tower-lift-profile. Tie la komparoj jam apartenas al $W$. La teoremo ankaŭ permesas komparojn en la pli granda kovre loka klaso.

=== Kriterio por kompari kompletigitajn semantikojn

Estu $F:cal(L) arrow cal(Y)$ natura interpreto en antaŭfasko de $(infinity,1)$-kategorioj kun Čech-deveno. La jenaj du provoj sufiĉas por ke la induktita mapo $cal(L)^(upright("sh")) arrow cal(Y)$ estu ekvivalento. Por ĉiu origina objekta paro, la cela mapfamilio estas la relativa faskigo de la origina mapfamilio per la mapo induktita de $F$. Ĉiu cela objekto estas loke ekvivalenta al la $F$-bildo de origina objekto.

La mapformulo pruvas plenan fidelecon ĉe originaj paroj sur ĉiu bazo. Por arbitra kompletigita paro reprezentu ambaŭ objektojn loke sur komuna kovro, uzante retrotiraĵojn por komuna rafinado. Ĉiu objekto en ĉiu Čech-grado tiam ankaŭ estas reprezentita per origina objekto ĝis ekvivalento, do deveno de mapspacoj pruvas plenan fidelecon por la paro. Por cela objekto elektu originan reprezentanton loke. Sur la Čech-nervo ĉiuj ĝiaj devenaj objektoj apartenas al la esencaj bildoj de la lokaj plene fidelaj funktoroj. Plena fideleco levas la koheran devenan diagramon al la kompletigo, kie deveno donas tutmondan antaŭbildon. Tio pruvas esencan surĵetecon. La kriterio kontrolas donitan interpreton, inkluzive de ebla komparo kun la toposaj algebroj de @hit-infinity-models. La provoj pri mapfamilioj kaj loka reprezentado estas pliaj postuloj por tia komparo.
