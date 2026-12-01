#import "../../math/notation.typ": Equiv, Glue, Path, base, glue, hcomp, kan
#let Fib = math.op("Fib")

== Ekvivalentaj datumoj en komputo de Glue <cubical-glue-equivalence-data>

La komparo de Glue-prezentoj en @cubical-structural-conversion inkluzivas la centrojn kaj kuntirajn vojojn de la parta ekvivalento. Ambaŭ kampoj povas influi la rezultan konstruilan rikordon. Laboru en la plena CCHM-signaturo kaj uzu la cirklan operacion kun malplena flanko $H(x)=hcomp^(i)[]x$ kaj ĝian konektan plenigon $F_x:Path_(S^1)(x,H(x))$ de @cubical-open-circle-records.

=== Ŝanĝo de la fibra centro

Por la antaŭa idento sur $S^1$, CCHM Sekcio 5.3 prenas kiel ĝian fibron ĉe $y$ la tipon $Fib_y=Sigma_(x:S^1) Path_(S^1)(y,x)$. Ĝia kutima centro estas $c_0(y)=(y,upright("refl")_y)$. La kuntiro de ĉi tiu centro al $(x,p)$ estas la linio
$
  K_y(x,p)(s)=(p(s), t mapsto p(s and t)).
$
Dua centro estas $c_1(y)=(H(y),F_y)$. Por kuntiri de $c_1(y)$ al ajna paro, kunligu la inverson de $K_y(c_1(y))$ kun la kutima kuntiro. Ambaŭ finpunktoj de ĉi tiu kunligo estas ekzaktaj per vojkunligo uzanta komponon kun la finpunktaj flankoj. Tio donas du termojn $e_0,e_1:Equiv(S^1,S^1)$ kun la sama antaŭa idento.

*Propozicio.* La Glue-linioj $D_j(i)=Glue[(i=1) mapsto (S^1,e_j)]S^1$ donas malsamajn komponojn kun malplena flanko el la komuna malsupra ĉapo $glue[bot mapsto base]base$. Ili estas respektive $H^2(base)$ kaj $H^3(base)$.

*Pruvo.* Ĉe $i=0$ la du partaj ekvivalentaj datumoj estas sur la malplena faco, kaj lokeco tie donas komunan ĉaptipon. Apliki unglue al la ĉapo donas $base$. La baza kompono en CCHM Sekcio 6.2 kaj Apendico A do estas $y=H(base)$. La unuforma interna faco $forall i . (i=1)$ estas malplena, kaj la ekstera flanko estas malplena. Laŭ CCHM Lemo 7, la etendo de la fibra paro estas kompono en la konstanta familio $Fib_y$ ekde la centro $c_j(y)$ kun malplena faco. La unua projekcio de ĉi tiu sumkompono estas cirkla kompono el la unua projekcio de la centro, do $H(y)$ por $j=0$ kaj $H(H(y))$ por $j=1$. La supra Glue-faco estas plena, do la fina enkonduko redonas tiun projekcion. La fermitaj cirklaj rikordoj de @cubical-ground-constructors distingas la du rezultojn en la plena signaturo. $square$ @cchm

=== Ŝanĝo de la kuntiro kun fiksa centro

Tenu la antaŭan mapon kaj la centron $c_0$ fiksaj. Skribu $h_y(b)(s)=K_y(b)(s)$ por la unua kuntiro ĉe paro $b$ en $Fib_y$. Por la dua kuntiro uzu la vojon
$
  h'_y(b)(s)=kan^(k) Fib_y[(s=0) or (s=1) mapsto h_y(b)(s)]h_y(b)(s),
$
kun la flanko konstanta laŭ $k$. Ĉe ambaŭ finpunktoj de $s$ la faco estas plena, do la du kuntiroj havas ekzakte la samajn finpunktojn. Skribu $e$ kaj $e'$ por la rezultaj ekvivalentoj.

*Propozicio.* En ekstera dimensio $u$, uzu unu el la du ekvivalentoj en la Glue-linio kun faco $(u=0) or (i=1)$, baza kaj parta tipo $S^1$, malplena ekstera flanko kaj ĉapo $glue[(u=0) mapsto base]base$. La du supraj termoj havas malsamajn cirklajn rikordojn.

*Pruvo.* La baza kompono estas denove $y=H(base)$, kaj la unuforma interna faco estas $(u=0)$. Sur tiu faco la parta kompono egalas $y$. La konserva vojo de CCHM Lemo 6 tie estas
$
  omega(s)=hcomp^(i)[(s=1) mapsto F_(base)(i)]base.
$
Ĝia malsupra fino estas $H(base)=y$, kaj ĝia supra fino estas $F_(base)(1)=y$. La preskribita fibra paro do estas $b=(y,omega)$ sur $(u=0)$. Etendo el la komuna centro uzas $h_y(b)$ aŭ $h'_y(b)$ sur tiu faco. La unua projekcio de $h_y(b)(s)$ estas $omega(s)$. La unua projekcio de la kuntiro $h'_y(b)(s)$ kun la aldona kompono estas
$
  hcomp^(k)[(s=0) or (s=1) mapsto omega(s)]omega(s)
$
per la regulo pri unua projekcio de sumkompono. Ĉar la supra Glue-faco estas plena, la rezulto estas la unua projekcio de la etendita paro, cirkla kesto kun ĉapo $y$ kaj ekstera faco $(u=0)$ uzanta la respektivan ĵus kalkulitan flankon. Ĉe la ĝenerala flanka dimensio $s$ sur tiu karto, la du flankrikordoj havas proprajn, malsamajn radikajn facojn $(s=1)$ kaj $(s=0) or (s=1)$. La ekstera kesto konservas sian flankan rikordon, ĉar $(u=0)$ estas propra ĉe ĝenerala $u$. Apartigo per la libera cirklo donas la aserton. $square$ @cchm

Ĉi tiuj ekzemploj testas proponitan komparon kiu forĵetas kampojn de la ekvivalentatestanto dum ĝi konservas la samajn tipojn, facon kaj antaŭan mapon. La ekzaktaj konverto kaj kompono en @cubical-structural-conversion konservas la kampojn uzatajn en ambaŭ kalkuloj.
