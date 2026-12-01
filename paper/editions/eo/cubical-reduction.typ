#import "../../math/notation.typ": Path, kan
#import "../../math/formulas.typ": cubicalBoundaryPeak, cubicalEmptyFaceSequence

= Tuteca redukto kaj lokaj juĝoj <cubical-directed-reduction>

La egaleco en @cubical-calculus estas kongruo de tipitaj esprimoj. Por konsideri direktitan redukton, fiksu krudajn termojn kun Church-anotacioj. Identigu termojn ĝis renomado de ligitaj variabloj, kaj komparu dimensiojn kaj facojn en iliaj relativaj algebroj. Prenu la kongruan fermon de la montritaj konstruaj, finpunktaj, sistemaj kaj Kan-komputoj kaj de la ĉeftranĉoj. Redukto povas okazi sub ligilo aŭ en sistema branĉo, en ĝia limigita kunteksto. Juĝa egaleco servas por tipado kaj por kontroli la premisojn de regulo. Egaleco donas reduktan paŝon, se ĝi estas unu el la fiksitaj direktitaj komputoj. Lokeco servas por tipado kaj por egalecjuĝoj. Tiu estas la kruda redukto uzata sube. @cchm

== Disbranĉiĝo sur nenula faco

*Propozicio.* Kruda redukto ne kunfluas eĉ ĉe juĝo sur nenula faco. La kontraŭekzemplo validas ankaŭ kun la kutimaj kuntiriĝaj $eta$-reguloj.

*Pruvo.* Prenu $x,y:bb(N)$ kaj $p:Path^(k)(bb(N), x, y)$, enkonduku dimension $i$ kaj limigu al $(i=0) or (i=1)$. Nomu la rezultan kuntekston $Gamma$. Ĉiu el la du branĉoj estas propra subfaco, kaj ilia intersekco estas la nula faco. La du jenaj termoj havas tipon $bb(N)$ en $Gamma$.
#cubicalBoundaryPeak

La branĉoj de $u$ kongruas sur sia intersekco per lokeco de la malplena kovro. Sur la unua faco ambaŭ termoj egalas al $x$, laŭ la branĉa komputo de sistemo kaj la finpunkta regulo de vojo. Sur la dua ambaŭ egalas al $y$. Lokeco do donas $u equiv v$. Malfortigu $u$ al $Gamma . k$ kaj uzu ĝin kiel la korpon de konstanta vojo. Per konverto eblas anotacii ambaŭ finpunktojn per $v$. La finpunkto apartenas al la tipdatumoj de la aplikokapo. La tranĉo de ĉi tiu kapo kun la abstraktaĵo ĉe $0$ kuntiriĝas per $beta$ al $u$ aŭ per la finpunkta regulo al $v$.

Neniu branĉfaco estas tuta en $Gamma$. La sistemo do ne havas branĉan paŝon, kaj la valoro de ĉiu branĉo estas variablo. Ankaŭ la ĉefa vojo de $v$ estas variablo. La du limigoj donas malsamajn valorojn por $i$, do $i$ egalas al neniu finpunkto en $Gamma$. Tial $v$ havas nek $beta$-paŝon nek finpunktan paŝon. La du termoj estas malsamaj neredukteblaj krudaj termoj kun anotacioj. Ili do havas neniun komunan reduktaĵon. $square$

La sama disbranĉiĝo povas aperi en parta flanko kun nenia ekstera faclimigo. Uzu tipvariablon $A:cal(U)$ anstataŭ $bb(N)$, termojn $x,y:A$ kaj $p:Path^(k) A x y$, kaj dimension $i$. Metu $psi=(i=0) or (i=1)$. Konstruu $u,v,q$ kiel supre sur $psi$. La apliko $v=p(i)$ estas difinita ankaŭ antaŭ limigo. Por freŝa $j$, konsideru $kan^(j) A[psi mapsto q(0)]v$. La komenco kaj la flanko juĝe egalas sur $psi$. La du flankaj paŝoj donas kunmetojn kun flankoj respektive $u$ kaj $v$. En la ekstera kunteksto $psi$ ne estas tuta kaj $A$ estas variablo, do nek la tutfaca regulo nek tipo-specifa kunmeta regulo aplikiĝas. Interne la du flankoj restas neredukteblaj. La du kunmetoj estas do malsamaj neredukteblaj termoj.

*Kondiĉo por korekto.* Supozu, ke ĝusta tipita redukto konservas la vojan $beta$-paŝon kaj la finpunktan paŝon por ĉiu elekto de juĝe egalaj anotacioj. Ĝi estas kunflua ĉe fiksa tipo se kaj nur se ĉiu paro $u equiv v$ ĉe tiu tipo havas komunan reduktaĵon. En la unua direkto uzu konstantan vojon kun korpo $u$ kaj anotaciitaj finpunktoj $v,v$. Apliku ĝin ĉe $0$ kaj kunigu la du rezultojn per kunflueco. En la alia direkto la du derivaĵoj de termo estas juĝe egalaj pro ĝusteco de la paŝoj. La supozo donas ilian kunigon. Kun forta normaligo, ĉi tiu kriterio igus normformojn kompleta invarianto de juĝa egaleco. Kontrolo de la nura sintaksa interkovro inter ĉeftranĉoj do ne sufiĉas por ĉi tiu rezulto.

== Senfina redukta vico sur la nula faco

*Propozicio.* Kruda kongrua redukto ne estas forte normaliga. Funkcia $beta$ sola jam donas kontraŭekzemplon.

*Pruvo.* En $Gamma . 0$ la malplena kovro donas al ĉiu esprimo kun ĝustaj ampleksoj ĉiun bonforman tipon. En la jenaj termoj ĉiuj aplikoj estas anotaciitaj per la ĉeftipo $bb(N) arrow bb(N)$. Tiel eblas tipi la variablon uzatan kiel funkcio en la korpo de $M$, kaj ĉiun kopion de $M$ uzatan kiel argumento.
#cubicalEmptyFaceSequence

Anstataŭigu $x$ per $M$ en la korpo de $M$ por ricevi $t_0 arrow t_1$. Por ĉiu $n$, apliku la saman kuntiron al la plej dekstra kopio de $t_0$ en $t_n$. Tio donas $t_(n+1)$. Ĉiu el tiuj termoj havas tipon $bb(N)$ sur la nula faco kaj iliaj grandoj strikte kreskas. Enmetu la vicon en sistemon kun branĉoj $1 mapsto 0$ kaj $0 mapsto t_0$. Lokeco de la malplena kovro donas kongruecon sur ilia intersekco. La sistemo havas tipon $bb(N)$ en $Gamma$. Redukto en ĝia nulfaca branĉo ebligas la saman senfinan vicon en nenula ekstera kunteksto. $square$ @cchm

== Elekti sistembranĉojn laŭ facaj komponantoj

Skribu la kuntekstan maskon kiel neredundan disjunkcion de nekonfliktaj finpunktaj konjunkcioj. Ĉiu konjunkcio $c$ donas limigitan kuntekston. Se $phi_1,dots,phi_m$ kovras la maskon, iu $phi_j$ estas tuta sur $c$. Efektive, anstataŭigo de la finpunktoj el $c$ igas la disjunkcion tuta en la restanta libera faclatiso. Tuta disjunkcia normformo bezonas malplenan konjunkcion, kiu venas de iu $phi_j$. Se du branĉoj estas tutaj, la intersekca premiso egaligas iliajn limigojn. Trarigardi la eksterajn sistemnodojn sur $c$ do finas per malkresko de la profundo. Per la tutfaca ekvacio ĉiu elektita folio egalas sur $c$ al sia antaŭa nodo, do la juĝa klaso ne dependas de la elekto de branĉoj. Se oni rafinas la kovron, la sama argumento validas sur ĉiu nova konjunkcio.

En la supra disbranĉiĝo la folioj de $u$ sur la du komponantoj estas $x,y$. La finpunkta komputo igas la samajn limigojn de $v$ reduktiĝi al tiu paro. La nula masko ne havas komponantojn kaj estas prezentebla per malplena familio sen viziti branĉon. Tio solvas la du konkretajn obstaklojn ĉe la lokaj prezentoj. Tuteca direktita kalkulo bezonus ankaŭ tipitan prezenton de tiuj familioj sub ĉiuj konstruoj kaj anstataŭigoj, kaj pruvon pri finiĝo de ilia interago kun komputo. La senredukta teoremo de Sterling kaj Angiuli por kartezia kuba tipteorio uzas stabiligitajn neŭtralajn termojn por trakti similajn ŝanĝojn de redukteblo sub dimensia anstataŭigo. @sterling-angiuli

#include "cubical-faces.typ"
#include "cubical-dependent-descent.typ"
#include "cubical-dimension-substitution.typ"
#include "cubical-kan.typ"
#include "cubical-kan-decomposition.typ"
#include "cubical-guard-comparison.typ"
#include "cubical-type-skeletons.typ"
#include "cubical-type-inversion.typ"
#include "cubical-computable-instances.typ"
#include "cubical-witnesses.typ"
#include "cubical-renaming-gluing.typ"
#include "cubical-realignment.typ"
#include "cubical-glue-witnesses.typ"
#include "cubical-residuals.typ"
#include "cubical-nat-witnesses.typ"
#include "cubical-natural-rank.typ"
#include "cubical-reflection.typ"
#include "cubical-neutral-codes.typ"
#include "cubical-witness-smallness.typ"
#include "cubical-ranked-dispatch.typ"
#include "cubical-structural-conversion.typ"
#include "cubical-dependent-composition-frames.typ"
#include "cubical-coherent-cast-composition.typ"
#include "cubical-composition-classifier.typ"
#include "cubical-finite-witnesses.typ"
#include "cubical-opaque-composition.typ"
#include "cubical-readback.typ"
#include "cubical-universe-free-normalization.typ"
#include "cubical-predicative-displays.typ"
#include "cubical-effective-interpreter.typ"
#include "cubical-shell-totality.typ"
#include "cubical-russell-normalization.typ"
#include "cubical-universe-endpoint-overlap.typ"
#include "cubical-universe-line-comparison.typ"
#include "cubical-canonical-display-rigidity.typ"

#include "cubical-universe-system-descent.typ"
#include "cubical-eliminator-comparison.typ"
#include "cubical-derivation-coherence.typ"
#include "cubical-normal-codes.typ"
#include "cubical-ready-certificates.typ"
#include "cubical-scheduled-fields.typ"
#include "cubical-checked-kan-judgements.typ"
#include "cubical-recursive-dependent-cuts.typ"
#include "cubical-boundary-normalization.typ"
#include "cubical-masked-wall-compilation.typ"
#include "cubical-recursive-local-systems.typ"
#include "cubical-open-system-cuts.typ"
#include "cubical-value-selected-families.typ"
#include "cubical-open-nat-reduction.typ"
#include "cubical-higher-recursion.typ"
#include "cubical-certified-path-computation.typ"
#include "cubical-ground-constructors.typ"
#include "cubical-open-circle-records.typ"
#include "cubical-glue-equivalence-data.typ"
#include "cubical-open-circle-functions.typ"
#include "cubical-type-checking.typ"
#include "cubical-mixed-confluence.typ"
#include "cubical-first-order-conversion.typ"
#include "cubical-dependent-vector-checking.typ"
#include "cubical-mixed-path-systems.typ"
#include "cubical-local-path-cuts.typ"
#include "cubical-checked-kan.typ"
#include "cubical-nat-product-kan.typ"
#include "cubical-glue-circle-kernels.typ"
#include "cubical-line-equivalence.typ"
#include "cubical-coded-glue.typ"
#include "cubical-glue-sections.typ"
#include "cubical-presheaf-kan.typ"
#include "cubical-cchm-glue.typ"
#include "cubical-glue-base-change.typ"
#include "cubical-representable-russell.typ"
#include "cubical-russell-decoding.typ"
#include "cubical-universe-fibrancy.typ"
#include "cubical-unglue-and-paths.typ"
#include "cubical-univalence-comparisons.typ"
#include "cubical-relative-equivalence.typ"
#include "cubical-guarded-circle-reduction.typ"
#include "cubical-hereditary-circle.typ"
#include "cubical-dependent-contextual-normalization.typ"
#include "cubical-chart-replication.typ"
#include "cubical-local-dependent-observation.typ"
#include "cubical-observation-normalization.typ"

#include "cubical-observation-towers.typ"
