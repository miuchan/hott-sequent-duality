#import "../../math/notation.typ": Idmap, Map

== Kohereco de unaria vorta leĝo <hit-unary-coherence-obstruction>

Konsideru la striktan leĝon $s^2=Idmap_X$ por unu rekursia unaria operacio. Unu maniero malstriktigi ĝin en testaj spacoj estas doni memmapon $s:X arrow X$ kaj vojon $h:s^2 => Idmap_X$ en $Map(X,X)$. Homotopie kohera ago de la cikla grupo $C_2$ donas tian vojon kiel la bildon de la paro de neidentaj elementoj. Ĝi ankaŭ postulas, ke la du vojoj de $s^3$ al $s$ estu homotopiaj kun fiksaj finpunktoj:
$ s h = h s. $
Ĉi tie kaj sube egaleco de vojoj signifas egalecon en la fundamenta grupoido de la mapa spaco. Efektive, la triopo de neidentaj elementoj estas 3-simplekso en la nervo de la unuobjekta kategorio $B C_2$. En la homotopie kohera nervo, la mapa objekto de la unua ĝis la lasta vertico de tiu simplekso estas la kvadrato de subaroj de ĝiaj du internaj verticoj. Ĝia rando komparas la du reduktojn de $s^3$. La lateroj el la du degeneraj facoj estas konstantaj, kaj la aliaj aplikas $h$ antaŭ aŭ post $s$. La kvadrato donas la postulatan homotopion. Ĉi tie oni uzas la koheran nervon de kategorio riĉigita per Kan-kompleksoj laŭ la Difinoj 1.1.5.1 kaj 1.1.5.5 de Lurie. @lurie-higher-topos

*Propozicio.* Datumoj por involucio kun nur elektita kvadratvojo povas malobei ĉi tiun egalecon. La malobeo restas post ŝanĝo de la portanto per ekvivalento kongrua kun la elektita vojo.

*Pruvo.* Por la invarianco laboru en la 2-kategorio akirita prenante la fundamentajn grupoidojn de la mapaj spacoj en Kan-riĉigita modelo de spacoj. Estu $u:X arrow X'$ ekvivalento kaj $alpha:u s => s' u$ inversigebla 2-ĉelo. Skribu $alpha_n:u s^n => s'^n u$ por la ripeta apliko de $alpha$. Kongrueco kun la elektitaj vojoj estas la ekzakta 2-ĉela egaleco $u h=(h' u) compose alpha_2$. La interŝanĝa leĝo donas
$
  alpha compose u(h s) &= (h' s' u) compose alpha_3, \
  alpha compose u(s h) &= (s' h' u) compose alpha_3.
$
Por la unua egaleco uzu kongruecon sur la unuaj du kopioj de $s$ por vastigi $u h s$, kaj poste interŝanĝu $alpha$ kun $h'$. Por la dua interŝanĝu $alpha$ kun $h$ kaj poste apliku kongruecon sur la lastaj du kopioj. La du malkomponoj de $alpha_3$ koincidas per la interŝanĝa leĝo. Nuligo de $alpha$, $alpha_3$ kaj postkompono per $u$ donas la invarianton en ambaŭ direktoj.

Por la ekzemplo prenu la kompleksan unuocirklon kun $s(z)=bar(z)$ kaj $h_t(z)=exp(2 pi upright("i") t) z$, kie $0 <= t <= 1$. La egaleco $s^2=Idmap_X$ validas jam por la mapoj, do tiu rotacia maŝo estas permesita kiel la elektita vojo. Taksado de $s h$ kaj $h s$ ĉe $z=1$ donas maŝojn kun volvonombroj respektive $-1$ kaj $1$. Homotopio de la vojoj kun fiksaj finpunktoj donus homotopion de tiuj maŝoj kun fiksa bazpunkto, kio ne eblas. $square$

Strikta involucio donas la konstantan vojon, do la ekzemplo ne povas veni de strikta involucio per ekvivalento de portantoj kiu respektas la elektitan vojon. La sama obstrukco ekskludas la ekzemplon el datumoj eltiritaj de homotopie kohera ago de $C_2$. Aldoni nur unu vojon por la vorta leĝo do permesas kromajn datumojn. La fonto de la kohera komparo restas la nervo de $B C_2$, inkluzive ĝiajn pli altajn simpleksojn.
