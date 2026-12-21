import CubicalSignatureNativeBasedJMethodPathTransport
import CubicalSignatureNativeRelativeSectionCubes
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativeMarkedJMethodComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap)
open SignatureNativeRelativeSectionCubes (join join_end evaluate evaluate_end)
open SignatureNativeBasedJMethodPathTransport (MethodPath)
open BasedIdentity (PointedFamily PointedMap Motive)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

section Native

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {arity : Shape P} {X Y : Model arity} (move : Arrow X Y)

variable {A : Context.{u}} (base : Map A (arity.space X.old)) (first last : Map A X.total)
  (firstOver : first.thenMap X.projection = base) (lastOver : last.thenMap X.projection = base)
  (same : first.thenMap move.value.value = last.thenMap move.value.value)

include firstOver lastOver same in
/-- The original matching request retains both the source argument and
    the actual later member. Hence both reads make the same request. -/
theorem sameMatching :
    first.thenMap (matchingMap move) = last.thenMap (matchingMap move) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) same)
    ((congrArg (fun map => map.apply point) firstOver).trans (congrArg (fun map => map.apply point) lastOver).symm))

variable (mark : UniformFillers (over := matchingMap move) Cofibrations.original)

private def overMatching : RelativeMapHomotopy (first.thenMap (matchingMap move)) (matchingMap move) :=
  join mark (first.thenMap (matchingMap move)) first last rfl
    (sameMatching move base first last firstOver lastOver same).symm

/-- An original marked matching comparison lifts a whole path between
    the two methods, over their shared argument and later observation. -/
def underMark : RelativeMapHomotopy base X.projection where
  line := (overMatching move base first last firstOver lastOver same mark).line
  lineAt point := (congrArg (fun value => value.val.2)
    ((overMatching move base first last firstOver lastOver same mark).lineAt point)).trans
      (congrArg (fun map => (arity.space X.old).restrict (map.apply point) CubeSub.weaken) firstOver)
  natural := (overMatching move base first last firstOver lastOver same mark).natural

theorem underMark_end (side : Bool) :
    ((underMark move base first last firstOver lastOver same mark).atEnd side).value =
      if side then last else first :=
  join_end mark (first.thenMap (matchingMap move)) first last rfl
    (sameMatching move base first last firstOver lastOver same).symm side

/-- The image of the entire method path under the original marked
    arrow is the stationary read of the agreed later member. -/
theorem underMark_stationary {d : Nat} (point : A.At d) :
    move.value.value.apply ((underMark move base first last firstOver lastOver same mark).line point) =
      Y.total.restrict (move.value.value.apply (first.apply point)) CubeSub.weaken :=
  congrArg (fun value => value.val.1) ((overMatching move base first last firstOver lastOver same mark).lineAt point)

omit same in
include firstOver lastOver mark in
/-- A stationary later observation is an exact condition for such a
    path under an original relative mark. -/
theorem common_iff_stationary :
    first.thenMap move.value.value = last.thenMap move.value.value ↔
      ∃ line : RelativeMapHomotopy base X.projection,
        (line.atEnd false).value = first ∧ (line.atEnd true).value = last ∧
        ∀ {d} (point : A.At d),
          move.value.value.apply (line.line point) =
            Y.total.restrict (move.value.value.apply (first.apply point)) CubeSub.weaken := by
  constructor
  · intro common
    exact ⟨underMark move base first last firstOver lastOver common mark,
      underMark_end move base first last firstOver lastOver common mark false,
      underMark_end move base first last firstOver lastOver common mark true,
      underMark_stationary move base first last firstOver lastOver common mark⟩
  · rintro ⟨line, _, upper, image⟩
    apply Map.equal_of_apply_eq
    intro d point
    exact ((restrict_weaken_close Y.total (move.value.value.apply (first.apply point)) true).symm.trans
      (congrArg (fun value => Y.total.restrict value (CubeSub.close true)) (image point)).symm).trans
        ((move.value.value.natural (line.line point) (CubeSub.close true)).trans
          (congrArg (fun m => move.value.value.apply (m.apply point)) upper))

section Recheck

variable {host : Host.{u}} {scope : Scope.{u}} {method : RawTerm}
  {code : Map scope.total russellUniverse.{u}} {firstMember lastMember : MemberAt code}
  (lexical : Map A scope.total) {chartBase : Map (arity.space Y.old) scope.total}
  (reader : FamilyMap Y.projection (Russell.decodeFibrant code).family.projection chartBase) (cartesian : reader.Lift)
  (firstChecked : (RawTerm.elaborate host scope method).bind Value.eraseCore = some (.member code firstMember))
  (lastChecked : (RawTerm.elaborate host scope method).bind Value.eraseCore = some (.member code lastMember))
  (firstReads : (first.thenMap move.value.value).thenMap reader.value = lexical.thenMap firstMember.term.name)
  (lastReads : (last.thenMap move.value.value).thenMap reader.value = lexical.thenMap lastMember.term.name)

include firstOver lastOver cartesian firstChecked lastChecked firstReads lastReads in
/-- The common later observation can itself be verified from the same
    written checked method. The later Cartesian reader reflects the
    member equality once the original argument is shared. -/
theorem common_from_checked :
    first.thenMap move.value.value = last.thenMap move.value.value := by
  have members : firstMember = lastMember :=
    eq_of_heq (Synthesized.member.inj (Option.some.inj (firstChecked.symm.trans lastChecked))).2
  have reads := firstReads.trans ((congrArg (fun term => lexical.thenMap term.term.name) members).trans lastReads.symm)
  apply Map.equal_of_apply_eq
  intro d point
  apply cartesian.ext
  · exact (move.value.over (first.apply point)).trans
      ((congrArg (arity.change move.old).apply
        ((congrArg (fun m => m.apply point) firstOver).trans
          (congrArg (fun m => m.apply point) lastOver).symm)).trans
        (move.value.over (last.apply point)).symm)
  · exact congrArg (fun m => m.apply point) reads

end Recheck

end Native

section CheckedMethods

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  {X Y : (P.adjoinUniverse arity).models.Obj} (move : (P.adjoinUniverse arity).models.Hom X Y)
  (marked : (P.adjoinUniverse arity).Marked move)
  {C D : Context.{u}} {source : PointedFamily.{u+1,u+1} C} {target : PointedFamily.{u+1,u+1} D}
  {change : Map C D} {pointed : PointedMap source target change}
  {before : Motive.{u+1,u+1,u+1} source} {after : Motive.{u+1,u+1,u+1} target}
  (values : FamilyMap before.over after.over pointed.basedMap)

/-- Two native reads of the prepared methods use the same reached
    source argument and the same full later observation. The reader
    compares them to the original two typed reflexivity methods. -/
structure MethodReads where
  parameter : Map C (arity.space X.old)
  first : Map C X.total
  last : Map C X.total
  firstOver : first.thenMap X.projection = parameter
  lastOver : last.thenMap X.projection = parameter
  common : first.thenMap move.value.value = last.thenMap move.value.value
  reader : Map X.total after.total
  baseRead : Map (arity.space X.old) target.based
  readerOver : reader.thenMap after.over = X.projection.thenMap baseRead
  parameterRead : parameter.thenMap baseRead = change.thenMap target.reflexivity
  transported : first.thenMap reader = before.method.thenMap values.value
  target : last.thenMap reader = change.thenMap after.method

variable (reads : MethodReads move values)

private def readPath : RelativeMapHomotopy (reads.parameter.thenMap reads.baseRead) after.over :=
  evaluate reads.parameter
    (underMark move reads.parameter reads.first reads.last reads.firstOver reads.lastOver reads.common (Classical.choice marked.2))
    reads.reader reads.baseRead reads.readerOver

private theorem rebase_end {A E K : Context.{u}} {a b : Map A K} {over : Map E K}
    (equal : a = b) (line : RelativeMapHomotopy a over) (side : Bool) :
    (((equal ▸ line : RelativeMapHomotopy b over)).atEnd side).value = (line.atEnd side).value := by
  cases equal
  rfl

/-- The method path required by native J transport is derived from the
    original mark, the native reads and their exact lexical charts. -/
def methodPath : MethodPath pointed before after where
  values := values
  method := reads.parameterRead ▸ readPath move marked values reads
  transported :=
    (rebase_end reads.parameterRead (readPath move marked values reads) false).trans
      ((evaluate_end reads.parameter
        (underMark move reads.parameter reads.first reads.last reads.firstOver reads.lastOver reads.common (Classical.choice marked.2))
        reads.reader reads.baseRead reads.readerOver false).trans
        ((congrArg (fun m => m.thenMap reads.reader)
          (underMark_end move reads.parameter reads.first reads.last reads.firstOver reads.lastOver reads.common
            (Classical.choice marked.2) false)).trans reads.transported))
  chosen :=
    (rebase_end reads.parameterRead (readPath move marked values reads) true).trans
      ((evaluate_end reads.parameter
        (underMark move reads.parameter reads.first reads.last reads.firstOver reads.lastOver reads.common (Classical.choice marked.2))
        reads.reader reads.baseRead reads.readerOver true).trans
        ((congrArg (fun m => m.thenMap reads.reader)
          (underMark_end move reads.parameter reads.first reads.last reads.firstOver reads.lastOver reads.common
            (Classical.choice marked.2) true)).trans reads.target))

end CheckedMethods

end
end NatCubical.Glue.Sections.SignatureNativeMarkedJMethodComparison
