import CubicalSignatureRelativeProfilePullbacks

namespace NatCubical.Glue.Sections.SignatureRelativeProfileMatchingComposition

open SignatureRelativeProfilePullbacks (matching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

section Composition

variable {X Y Z A B C : Presheaf.{u}}
  (p : Map X A) (q : Map Y B) (r : Map Z C)
  (a : Map X Y) (b : Map Y Z) (i : Map A B) (j : Map B C)
  (first : a.thenMap q = p.thenMap i) (next : b.thenMap r = q.thenMap j)

include first next in
theorem square : (a.thenMap b).thenMap r = p.thenMap (i.thenMap j) :=
  (congrArg a.thenMap next).trans (congrArg (fun m => m.thenMap j) first)

private abbrev whole := (i.thenMap j).pullback r

private def request : Map (whole r i j) (j.pullback r) where
  apply x := ⟨(x.val.1, i.apply x.val.2), x.property⟩
  natural x sub := Subtype.ext (Prod.ext rfl (i.natural x.val.2 sub))

private abbrev pulled := (matching q r b j next).pullback (request r i j)

private def pack : Map (i.pullback q) (pulled q r b i j next) where
  apply x := ⟨(⟨(b.apply x.val.1, x.val.2), (congrArg j.apply x.property).trans
    (congrArg (fun m => m.apply x.val.1) next).symm⟩, x.val.1),
    Subtype.ext (Prod.ext rfl x.property.symm)⟩
  natural x sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (b.natural x.val.1 sub) rfl)) rfl)

private def unpack : Map (pulled q r b i j next) (i.pullback q) where
  apply x := ⟨(x.val.2, x.val.1.val.2), (congrArg (fun v => v.val.2) x.property).symm⟩
  natural _ _ := rfl

/-- The two consecutive relative matching problems retain the whole
    target cube and both original profile coordinates. -/
def comparison : Iso (i.pullback q) (pulled q r b i j next) where
  forward := pack q r b i j next
  backward := unpack q r b i j next
  backward_forward _ := Subtype.ext rfl
  forward_backward x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg (fun v => v.val.1) x.property) rfl)) rfl)

/-- The composite relative matching map has chosen uniform fillers
    when both original relative matching maps do. -/
def composeUniform (firstFill : UniformFillers (over := matching p q a i first) Cofibrations.original)
    (nextFill : UniformFillers (over := matching q r b j next) Cofibrations.original) :
    UniformFillers (over := matching p r (a.thenMap b) (i.thenMap j) (square p q r a b i j first next))
      Cofibrations.original := by
  let pulledFill := nextFill.pullback (request r i j)
  let chart := comparison q r b i j next
  let upper := (matching q r b j next).pullbackProjection (request r i j)
  let firstMap := matching p q a i first
  let comp := (firstMap.thenMap chart.forward).thenMap upper
  have compFill : UniformFillers (over := comp) Cofibrations.original :=
    firstFill.compose (UniformFillers.retract (larger := upper) (over := chart.forward.thenMap upper) {
      intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare x := congrArg upper.apply (chart.forward_backward x)
      domainCancel := chart.backward_forward
      baseCancel _ := rfl } pulledFill)
  exact compFill

end Composition

section Inverses

variable {X Y A B : Presheaf.{u}} {p : Map X A} {q : Map Y B} {a : Map X Y} {i : Map A B}
  (agrees : a.thenMap q = p.thenMap i)
  (tot : Iso X Y) (profile : Iso A B) (readTot : tot.forward = a) (readProfile : profile.forward = i)

/-- A strict isomorphism of displayed maps induces an isomorphism
    on the original relative matching targets. -/
def matchingInverse : Iso X (i.pullback q) where
  forward := matching p q a i agrees
  backward := (i.pullbackProjection q).thenMap tot.backward
  backward_forward x := by
    change tot.backward.apply (a.apply x) = x
    exact (congrArg tot.backward.apply (congrArg (fun m => m.apply x) readTot).symm).trans (tot.backward_forward x)
  forward_backward x := by
    have total : a.apply (tot.backward.apply x.val.1) = x.val.1 :=
      (congrArg (fun m => m.apply (tot.backward.apply x.val.1)) readTot).symm.trans (tot.forward_backward x.val.1)
    have named : i.apply (p.apply (tot.backward.apply x.val.1)) = i.apply x.val.2 :=
      (congrArg (fun m => m.apply (tot.backward.apply x.val.1)) agrees).symm.trans
        ((congrArg q.apply total).trans x.property.symm)
    have forward : profile.forward.apply (p.apply (tot.backward.apply x.val.1)) = profile.forward.apply x.val.2 :=
      (congrArg (fun m => m.apply (p.apply (tot.backward.apply x.val.1))) readProfile).trans
        (named.trans (congrArg (fun m => m.apply x.val.2) readProfile).symm)
    have source : p.apply (tot.backward.apply x.val.1) = x.val.2 :=
      (profile.backward_forward _).symm.trans
        ((congrArg profile.backward.apply forward).trans (profile.backward_forward _))
    exact Subtype.ext (Prod.ext total source)

def inverseUniform : UniformFillers (over := matching p q a i agrees) Cofibrations.original :=
  let w := matchingInverse agrees tot profile readTot readProfile
  UniformFillers.retract (larger := Map.identityMap (i.pullback q)) {
    intoDomain := w.forward
    backDomain := w.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := w.forward_backward
    domainCancel := w.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ _)


/-- If the profile map is an isomorphism, the relative matching
    target is the original codomain with a uniquely determined
    source profile. -/
def forgetMatching (profile : Iso A B) (readProfile : profile.forward = i) :
    Iso (i.pullback q) Y where
  forward := i.pullbackProjection q
  backward := ⟨fun y => ⟨(y, profile.backward.apply (q.apply y)),
      (congrArg (fun m => m.apply (profile.backward.apply (q.apply y))) readProfile).symm.trans (profile.forward_backward _)⟩,
    fun y sub => Subtype.ext (Prod.ext rfl ((profile.backward.natural (q.apply y) sub).trans
      (congrArg profile.backward.apply (q.natural y sub))))⟩
  backward_forward x := Subtype.ext (Prod.ext rfl
    ((congrArg profile.backward.apply x.property.symm).trans
      ((congrArg (fun m => profile.backward.apply (m.apply x.val.2)) readProfile).symm.trans
        (profile.backward_forward _))))
  forward_backward _ := rfl

def uniformFromAbsolute (profile : Iso A B) (reads : profile.forward = i)
    (chosen : UniformFillers (over := a) Cofibrations.original) :
    UniformFillers (over := matching p q a i agrees) Cofibrations.original :=
  let origin := forgetMatching profile reads (q := q)
  UniformFillers.retract (larger := a) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := origin.forward
    backBase := origin.backward
    intoSquare _ := rfl
    backSquare x := origin.backward_forward ((matching p q a i agrees).apply x) |>.symm
    domainCancel _ := rfl
    baseCancel := origin.backward_forward } chosen

def uniformToAbsolute (profile : Iso A B) (reads : profile.forward = i)
    (chosen : UniformFillers (over := matching p q a i agrees) Cofibrations.original) :
    UniformFillers (over := a) Cofibrations.original :=
  let origin := forgetMatching profile reads (q := q)
  UniformFillers.retract (larger := matching p q a i agrees) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := origin.backward
    backBase := origin.forward
    intoSquare x := (origin.backward_forward ((matching p q a i agrees).apply x)).symm
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel := origin.forward_backward } chosen

end Inverses

open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)

/-- A literal total pullback makes its relative matching map a
    strict isomorphism, with chosen uniform lifts. -/
def uniformOfPullback {X Y A B : Presheaf.{u}} {p : Map X A} {q : Map Y B} {a : Map X Y} {i : Map A B}
    (pull : TotalPullback q i a p) : UniformFillers (over := matching p q a i pull.square) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap (i.pullback q)) {
    intoDomain := matching p q a i pull.square
    backDomain := pull.unpack
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare x := Subtype.ext (Prod.ext
      (congrArg (fun m => m.apply x) pull.unpack_left) (congrArg (fun m => m.apply x) pull.unpack_right))
    domainCancel := pull.unpack_pair
    baseCancel _ := rfl } (UniformFillers.identity _ _)

end NatCubical.Glue.Sections.SignatureRelativeProfileMatchingComposition
