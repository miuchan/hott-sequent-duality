import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativePairedUniformMoves

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {A A' D D' K : Presheaf.{u}} {p : Map A K} {p' : Map A' K} {q : Map D K} {q' : Map D' K}

/-- The actual pullback-pair action at a common base. -/
def map (a : Map A A') (b : Map D D') (overA : a.thenMap p' = p) (overD : b.thenMap q' = q) :
    Map (q.pullback p) (q'.pullback p') where
  apply x := ⟨(a.apply x.val.1, b.apply x.val.2),
    (congrArg (fun m => m.apply x.val.2) overD).trans
      (x.property.trans (congrArg (fun m => m.apply x.val.1) overA).symm)⟩
  natural x sub := Subtype.ext (Prod.ext (a.natural x.val.1 sub) (b.natural x.val.2 sub))

private abbrev readLeft (q : Map D K) (p' : Map A' K) := q.pullbackProjection p'

private def leftChart (a : Map A A') (overA : a.thenMap p' = p) :
    Iso (q.pullback p) (a.pullback (readLeft q p')) where
  forward := ⟨fun x => ⟨((map a (Map.identityMap _) overA rfl).apply x, x.val.1), rfl⟩,
    fun x sub => Subtype.ext (Prod.ext ((map a (Map.identityMap _) overA rfl).natural x sub) rfl)⟩
  backward := ⟨fun x => ⟨(x.val.2, x.val.1.val.2), x.val.1.property.trans
    ((congrArg p'.apply x.property.symm).trans (congrArg (fun m => m.apply x.val.2) overA))⟩,
    fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext x.property rfl)) rfl)

private abbrev readRight (q' : Map D' K) (p : Map A K) := q'.pullbackForget p

private def rightChart (b : Map D D') (overD : b.thenMap q' = q) :
    Iso (q.pullback p) (b.pullback (readRight q' p)) where
  forward := ⟨fun x => ⟨((map (Map.identityMap _) b rfl overD).apply x, x.val.2), rfl⟩,
    fun x sub => Subtype.ext (Prod.ext ((map (Map.identityMap _) b rfl overD).natural x sub) rfl)⟩
  backward := ⟨fun x => ⟨(x.val.1.val.1, x.val.2), (congrArg (fun m => m.apply x.val.2) overD).symm.trans
    ((congrArg q'.apply x.property).trans x.val.1.property)⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl x.property)) rfl)

private def leftUniform {cof : Cofibrations} (a : Map A A') (overA : a.thenMap p' = p)
    (chosen : UniformFillers (over := a) cof) :
    UniformFillers (over := map (q := q) a (Map.identityMap _) overA rfl) cof :=
  let e := leftChart (q := q) a overA
  UniformFillers.retract (larger := a.pullbackProjection (readLeft q p'))
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare x := congrArg (fun point => point.val.1) (e.forward_backward x)
      domainCancel := e.backward_forward
      baseCancel _ := rfl } (chosen.pullback (readLeft q p'))

private def rightUniform {cof : Cofibrations} (b : Map D D') (overD : b.thenMap q' = q)
    (chosen : UniformFillers (over := b) cof) :
    UniformFillers (over := map (p := p) (Map.identityMap _) b rfl overD) cof :=
  let e := rightChart (p := p) b overD
  UniformFillers.retract (larger := b.pullbackProjection (readRight q' p))
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare x := congrArg (fun point => point.val.1) (e.forward_backward x)
      domainCancel := e.backward_forward
      baseCancel _ := rfl } (chosen.pullback (readRight q' p))

/-- At a common base the two pointwise original uniform maps give an
    original uniform map on their actual compatible pairs. -/
def uniform {cof : Cofibrations} (a : Map A A') (b : Map D D') (overA : a.thenMap p' = p)
    (overD : b.thenMap q' = q) (first : UniformFillers (over := a) cof)
    (next : UniformFillers (over := b) cof) :
    UniformFillers (over := map a b overA overD) cof :=
  (leftUniform (q := q) a overA first).compose (rightUniform (p := p') b overD next)

end
end NatCubical.Glue.Sections.SignatureNativePairedUniformMoves
