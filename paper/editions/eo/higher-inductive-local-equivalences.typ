#import "../../math/notation.typ": Fun

== Kovre lokaj ekvivalentoj kaj Čech-kompletigo <hit-cover-local-repair>

Fiksu malgrandan kategorion $cal(C)$ de bazoj de kubaj antaŭfaskoj, en pli granda metateoria universo se necese, kun kongrua strikta reindeksado de la kontrolita signaturo laŭ ĝiaj sagoj. Elektu unumapajn kovrojn enhavantajn la identojn kaj fermitajn sub kunmeto kaj retiro en $cal(C)$. Oni povas preni la punkte surĵetajn unuformajn fibradojn por kiuj la reindeksado estas donita. Uzu la Grothendieck-an topologion laŭ kiu kribrilo kovras se ĝi enhavas elektitan kovron. Precipe ĉiuj Čech-eroj de kovro estas en la sito.

Estu $cal(L)(B)=cal(A)_B[W_B^(-1)]$ la lokalizita algebra antaŭfasko de @hit-cubical-derived-sections. Por strikta mapo $f$ super $B$, metu
$
  W_B^(upright("loc")) =
  { f : "estas kovro" v:T arrow B "kun" v^*f in W_T }.
$

*Teoremo.* Estas universala mapo de $cal(L)$ al antaŭfasko $cal(L)^(upright("sh"))$ de $(infinity,1)$-kategorioj kun kohera Čech-deveno ĉe tiuj kovroj. Inter originaj striktaj mapoj super $B$, ĝuste tiuj de $W_B^(upright("loc"))$ fariĝas ekvivalentoj en $cal(L)^(upright("sh"))(B)$. Tio estas la minimuma pligrandigo trudata de Čech-deveno al la originaj mapoj.

*Pruvo.* Uzu la prezenton per kompletaj Segal-spacoj
$
  X_n(B)=Fun([n],cal(L)(B))^(upright("core")),
$
kie la supra indico estas la maksimuma subgrupoido. Apliku spacvaloran faskigon $a$ en ĉiu grado. La topologia lokalizo estas maldekstre ekzakta laŭ Propozicio 6.2.2.7 kaj Korolario 6.2.1.6 de Lurie, do ĝi konservas la Segal-retrotiraĵojn. Por kontroli kompletecon, uzu $T_0=X_2 times_(X_1) X_0$, kun la longa eĝo de triangulo kaj la identa eĝo kiel la du mapoj. La projekcioj al la mallongaj eĝoj donas du mapojn el $T_0$ al $X_1$. Prenu ilian fibran produton $T arrow X_1$. Ĝia bildo estas la subobjekto $E(X)$ de ekvivalentaj eĝoj de $X_1$. La du trianguloj atestas maldekstran kaj dekstran inverson en la homotopia kategorio. Inverso kaj la du identecoj inverse liveras tian paron de trianguloj. La retrotiraĵo registras la triangulojn. Ĝia bildo retenas nur ilian ekziston. Tiu kalkulo estas punkta en spacaj antaŭfaskoj. @lurie-higher-topos @rezk

Faskigo konservas bildojn. Ĝi konservas monomorfiojn per maldekstra ekzakteco kaj efikajn epimorfiojn per Čech-realigoj, ĉar ĝi konservas finiajn limojn kaj kolimojn. Do $a E(X)$ estas la faska bildo de $T(a X) arrow a X_1$. La degenero identigas $a X_0$ kun tiu bildo laŭ la origina kompleteco. Sekve en la Segal-spaco $a(X)(B)$ punkto de la bildo estas vojligita en grado unu al idento, kaj do estas ekvivalento. Inverse punkta ekvivalento havas la du triangulajn atestojn kaj apartenas al la bildo. Tiel ĉiu $B$ donas kompletan spacon kaj la gradpostgrada fasko donas $cal(L)^(upright("sh"))$. Mapo al antaŭfasko prezentita per kompletaj Segal-spacoj kiuj estas faskoj gradpostgrade faktorumas tra ĉi tiu konstruo, per la gradpostgrada faskiga adjunkto en simpliciaj objektoj. La faska kondiĉo estas ekvivalenta al kohera Čech-deveno: la Čech-nervo de reprezenta unumapa kovro realigas la kribrilon kiun ĝi generas, kaj tiuj kribriloj formas bazon. @lurie-higher-topos

Por strikta $f$ ĉe $B$, estu $S_f$ la kribrilo de sagoj $u:T arrow B$ por kiuj $u^*f$ apartenas al $W_T$. Laŭ la saturo de @hit-cubical-derived-sections tio estas ĝuste la retiro de $E(X) arrow X_1$ laŭ la punkto sur la reprezenta $h_B$ klasifikita de $f$. Faskigo konservas tiun retrotiraĵon. La bildo de $f$ en $cal(L)^(upright("sh"))(B)$ estas ekvivalento ĝuste kiam la subfasko $a S_f arrow a h_B$ estas izomorfio. Ja faktori la sagopunkton tra la subobjekto de ekvivalentoj egalas doni sekcion de tiu monomorfio. Laŭ Lemo 6.2.2.16 de Lurie tio signifas ke $S_f$ estas kovra kribrilo, t.e. ke ĝi enhavas elektitan kovron. Ĉiu Čech-devena interpreto de $cal(L)$ inversigas tiujn originajn mapojn, ĉar en limo de Čech-diagramo la lokaj kategorioj detektas ekvivalentojn. $cal(L)^(upright("sh"))$ mem inversigas ĝuste tiujn originajn mapojn. Tio pruvas la minimuman aserton. $square$ @lurie-higher-topos

En sito enhavanta la nendisigitan kovron de @hit-algebra-cech-obstruction, $q$ apartenas al $W_B^(upright("loc"))$ kaj estas ekster $W_B$. Kohera deveno do trudas ŝanĝon de la origina klaso. La punkta lokalizo $cal(A)_B[(W_B^(upright("loc")))^(-1)]$ mapas al $cal(L)^(upright("sh"))(B)$. La faskiga konstruo ankaŭ kungluas lokajn objektojn, sagojn kaj pli altajn koherecojn, do la punkta inversigo sola ne pravigas Čech-teoremon. Se bazo-natura relativa interpreto en la toposa semantiko de @hit-coherent-cech-descent sendas la elektitajn kovrojn al efikaj epimorfioj kaj konservas iliajn Čech-diagramojn, ĝia faktorigo tra $cal(L)^(upright("sh"))$ sekvas el la sama universala eco.
