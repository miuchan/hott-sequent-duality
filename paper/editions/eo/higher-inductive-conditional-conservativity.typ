#import "../../math/notation.typ": fill

== Konservativeco de kondiĉaj rafinadoj <hit-conditional-conservativity>

Uzu la pozitivajn esence algebrajn prezentojn de @hit-conditional-initiality. Rafinado $T subset.eq T^+$ konservas laŭvorte la malnovajn specojn, operaciojn kaj domajnotestojn. Ĝi povas aldoni specojn, operaciojn kaj kondiĉajn leĝojn, ankaŭ sur malnovaj specoj. Fiksu $T$-algebron $A$. Ĝia libera etendo en la rafinado estas komenca inter $T^+$-algebroj kun strikta mapo de $A$ al ilia malnova redukto. Skribu $F A$ por ĝi kaj $eta_A:A arrow U(F A)$ por la mapo, kie $U$ forgesas la kromajn datumojn. Tiu estas la pozitiva diagramkonstruo de @hit-conditional-initiality.

_Nomita malnova fermita termo_ estas malnova specigita termo en kiu oni povas nomi elementojn de $A$ per konstantoj de iliaj specoj. En $T^+$-algebro sub $A$ interpretu la nomojn per la struktura mapo el $A$. Testo estas ĉu unu tia termo estas difinita aŭ ĉu du tiaj termoj de sama speco estas difinitaj kaj egalaj. Strikta modelebenigo ĉi tie estas strikta mapo injekcia ĉe ĉiu speco.

*Teoremo.* La jenaj kondiĉoj estas ekvivalentaj.

- Ĉiu testo de nomitaj malnovaj termoj kiu validas en ĉiuj $T^+$-algebroj sub $A$ jam validas en $A$.
- La unuo $eta_A$ estas injekcia ĉe ĉiu speco.
- $A$ havas striktan modelebenigon en la malnovan redukton de iu $T^+$-algebro.

*Pruvo.* Unue strikta modelebenigo reflektas difinecon kaj egalecojn de malnovaj termoj. Por apliko al efektivaj argumentvaloroj, induktu laŭ la bonfondita ordo de domajnodifinoj. Se la cela apliko estas difinita, ĉiu termo en ĝiaj testoj uzas pli fruajn operaciojn. Struktura indukto per tiuj reflektaj rezultoj donas taksojn ĉe la originaj argumentoj, kiuj mapiĝas al la testitaj celvaloroj. Injekcieco ĉe ĉiu speco reflektas egalecojn de difinitaj valoroj. Do la originaj argumentoj pasas la saman konjunkcion kaj la origina apliko estas difinita. Ĝia valoro mapiĝas al la cela rezulto per strikteco. Post la pruvo por ĉiuj operacisimboloj, rekursio laŭ malnovaj termoj donas ankaŭ reflekton por nestitaj aplikoj. La sama argumento montras ke la bildo de ebenigo estas fermita sub difinitaj malnovaj aplikoj al siaj elementoj.

Ĉiu pozitiva fermit-terma testo en $F A$ validas en ĉiu algebro sub $A$, ĉar striktaj mapoj konservas difinitajn taksojn kaj egalecojn. Inverse, $F A$ mem estas algebro sub $A$. Tial la universala testo estas ekvivalenta al la testo en $F A$. Se $eta_A$ estas injekcia, la reflekta lemo detektas tiujn testojn en $A$. Se malsamaj elementoj de $A$ ĉe sama speco havas saman bildon, egaleco de iliaj nomoj estas testo valida en $F A$ kaj malvalida en $A$. Tio pruvas la unuan ekvivalencon. Injekcia unuo mem estas ebenigo. Inverse, ebenigo en la redukton de etenda algebro faktorumiĝas tra $eta_A$ pro la universala eco, do la unuo devas esti injekcia. $square$

Supozu ke $A$ mem havas etendon al $T^+$ kun siaj malnovaj operacioj senŝanĝaj. Kiel $T^+$-algebro sub $A$ ĝi ricevas striktan mapon de $F A$ kies malnova redukto estas retrakto de $eta_A$. La unuo do estas disigita injekcio kaj la konservativa testo validas por la nomita diagramo de $A$. Tio ne postulas ke la kromaj operacioj estu unike determinitaj.

Kiel kuba ekzemplo, rafinado povas aldoni linian konstruilon por kongruaj malnovaj kestoj. Ĝia pozitiva testo kontrolas la malnovajn linion, flankon, komencon kaj malsupran kongruon. Ĝiaj ekvacioj preskribas la komencon kaj flankon laŭ la linio kun unuforma limigo. Ĉe dimensia argumento $r$ interpretu la konstruilon per la valoro ĉe $r$ de la elektita malnova plenigo
$ fill^(i)_ell [psi mapsto u] a_0, $
kun indeksa linio $ell$, flanka amplekso $psi$, flanko $u$ kaj komenco $a_0$. La konekta formulo de @cubical-calculus donas la malsupran finpunkton kaj flankon sur iliaj preskribitaj facoj kaj komutas kun limigo. Tiel oni etendas la malnovan algebron per operacio sur ĝuste la opoj pasantaj la teston. Pluraj tiaj aldonoj povas esti taksataj en dependeca ordo. Kromaj leĝoj devas validi post anstataŭigo de la preskribita plenigo. Sub tiuj kontroloj la retrakta argumento aplikiĝas al ĉiu malnova algebro.

=== Nova ĉelo povas aktivigi malnovan kondiĉan leĝon

Super la fina bazo prenu unu kuban specon $X$ kun punktoj $a,b$ kaj la ordinara elektita kompono. En la malnova signaturo aldonu kondiĉan egalecon en la nul-dimensia speco. Por ĉiu $x in X(I_c)$, se ĝiaj finpunktaj limigoj kontentigas $x(0)=a$ kaj $x(1)=b$, postulu $a=b$. Ambaŭ finpunktaj testoj uzas totalajn limigojn, kaj la konkludo egaligas jam difinitajn punktojn. Tio estas pozitiva leĝo de @hit-conditional-initiality. Ĝi havas konstantan duelementan antaŭfaskan modelon kun malsamaj $a,b$, ĉar ĉiu linio de konstanta antaŭfasko havas egalajn finpunktojn kaj neniam pasas la teston. Elektita kompono tie konservas la komencon per flanka kongruo kaj egaleco de la flankfinpunktoj. La strikta mapo al tiu modelo implicas ke $a,b$ estas malsamaj en la malnova komenca algebro.

Rafinu la signaturon per linia konstruilo kun finpunktoj $a,b$. La finpunktaj facoj estas disaj kaj la du randvaloroj estas tipitaj en la malnova signaturo. Oni povas doni la konstruilon per unu elemento en la $I_c$-speco kun preskribitaj limigoj, kaj ricevi la ceterajn okazojn per limigo. En ĉiu plena modelo de la rafinado la ĝenerala linio liveras la opon kiu kontentigas la malnovan teston, do la malnova leĝo donas $a=b$. La unuelementa modelo akceptas la rafinadon. Tamen la du nomoj el la malnova komenca algebro identiĝas sub la unuo en la novan komencan algebron. Tiel bone tipitaj aldonoj de randoj povas rompi konservativecon kiam malnovaj leĝoj aktiviĝas laŭ modelaj valoroj.
