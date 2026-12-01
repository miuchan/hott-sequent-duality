import CubicalSurfaceDependentBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

namespace SurfaceAt

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total}
variable {head : Derivation context domain} {tail : Derivation _ codomain}

/-- The first projection has the actual formed domain of the checked sum. -/
def firstChecked (pair : SurfaceAt scope (.sigma head tail)) : SurfaceAt scope head :=
  ⟨sigmaFirst pair.member, .first head pair.term, rfl⟩

/-- The second projection has the literal pull of the formed codomain
along this very term's first projection. -/
def secondChecked (pair : SurfaceAt scope (.sigma head tail)) :
    SurfaceAt scope (.pull tail (sigmaFirst pair.member).member) :=
  ⟨sigmaSecond pair.member, .second tail pair.term, rfl⟩

section Across

variable {old new : Presheaf.{0}} {source : Telescope old n} {target : Telescope new m}
variable {change : Map new old}
variable {domain : Small old} {codomain : Small domain.family.total}
variable {localDomain : Small new} {localCodomain : Small localDomain.family.total}
variable (headCmp : Comparison localDomain domain change)
variable (tailCmp : Comparison localCodomain codomain headCmp.map.value)
variable {head : Derivation old domain} {tail : Derivation _ codomain}
variable {localHead : Derivation new localDomain} {localTail : Derivation _ localCodomain}

theorem lambdaChecked_compares (head : Derivation old domain) (localHead : Derivation new localDomain)
    (body : SurfaceAt (.term source domain) tail) (localBody : SurfaceAt (.term target localDomain) localTail)
    (agrees : Section.Compares tailCmp body.member localBody.member) :
    Section.Compares (headCmp.pi tailCmp) (ExpectedType.lambdaResult head body).member
      (ExpectedType.lambdaResult localHead localBody).member :=
  pi_substitute_lambda headCmp tailCmp body.member localBody.member agrees

theorem firstChecked_compares (pair : SurfaceAt source (.sigma head tail))
    (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    Section.Compares headCmp pair.firstChecked.member localPair.firstChecked.member :=
  sigma_substitute_first headCmp tailCmp pair.member localPair.member agrees

/-- The comparison for the second projection is over the parameter
map and between the fibres actually selected by the two first
projections. It carries the chosen Kan-preservation proof. -/
def secondComparison (pair : SurfaceAt source (.sigma head tail)) (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    Comparison (localCodomain.reindex (sigmaFirst localPair.member).member)
      (codomain.reindex (sigmaFirst pair.member).member) change :=
  selectedBody headCmp tailCmp (sigmaFirst pair.member) (sigmaFirst localPair.member)
    (firstChecked_compares headCmp tailCmp pair localPair agrees)

theorem secondChecked_compares (pair : SurfaceAt source (.sigma head tail))
    (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    Section.Compares (secondComparison headCmp tailCmp pair localPair agrees)
      pair.secondChecked.member localPair.secondChecked.member :=
  sigma_substitute_second headCmp tailCmp pair.member localPair.member agrees

/-- Introduce the independently checked target body in its actual
binder scope. Restore the pulled source formation only after building
the target lambda. -/
def lambdaAcross (head : Derivation old domain) (localHead : Derivation new localDomain)
    (body : SurfaceAt (.term source domain) tail) (localBody : SurfaceAt (.term target localDomain) localTail)
    (agrees : Section.Compares tailCmp body.member localBody.member) :
    SurfaceAt target (.pull (.pi head tail) change) :=
  restorePull (headCmp.pi tailCmp) (.pi head tail) (lambda body.member)
    (ExpectedType.lambdaResult localHead localBody)
    (lambdaChecked_compares headCmp tailCmp head localHead body localBody agrees)

theorem lambdaAcross_reading (head : Derivation old domain) (localHead : Derivation new localDomain)
    (body : SurfaceAt (.term source domain) tail) (localBody : SurfaceAt (.term target localDomain) localTail)
    (agrees : Section.Compares tailCmp body.member localBody.member) :
    (lambdaAcross headCmp tailCmp head localHead body localBody agrees).term.inferredMember =
      ((ExpectedType.lambdaResult head body).pullChecked target change).term.inferredMember := by
  rw [literalReading, literalReading]
  rfl

theorem lambdaAcross_tree (head : Derivation old domain) (localHead : Derivation new localDomain)
    (body : SurfaceAt (.term source domain) tail) (localBody : SurfaceAt (.term target localDomain) localTail)
    (agrees : Section.Compares tailCmp body.member localBody.member) :
    (lambdaAcross headCmp tailCmp head localHead body localBody agrees).term.ruleTree =
      .node .lambda [localBody.term.ruleTree] :=
  restorePull_tree _ _ _ _ (lambdaChecked_compares headCmp tailCmp head localHead body localBody agrees)

def firstAcross (pair : SurfaceAt source (.sigma head tail)) (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) : SurfaceAt target (.pull head change) :=
  restorePull headCmp head pair.firstChecked.member localPair.firstChecked
    (firstChecked_compares headCmp tailCmp pair localPair agrees)

theorem firstAcross_reading (pair : SurfaceAt source (.sigma head tail))
    (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    (firstAcross headCmp tailCmp pair localPair agrees).term.inferredMember =
      (pair.firstChecked.pullChecked target change).term.inferredMember := by
  rw [literalReading, literalReading]
  rfl

theorem firstAcross_tree (pair : SurfaceAt source (.sigma head tail))
    (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    (firstAcross headCmp tailCmp pair localPair agrees).term.ruleTree = .node .first [localPair.term.ruleTree] :=
  restorePull_tree _ _ _ _ (firstChecked_compares headCmp tailCmp pair localPair agrees)

def secondAcross (pair : SurfaceAt source (.sigma head tail)) (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    SurfaceAt target (.pull (.pull tail (sigmaFirst pair.member).member) change) :=
  restorePull (secondComparison headCmp tailCmp pair localPair agrees)
    (.pull tail (sigmaFirst pair.member).member) pair.secondChecked.member localPair.secondChecked
    (secondChecked_compares headCmp tailCmp pair localPair agrees)

theorem secondAcross_reading (pair : SurfaceAt source (.sigma head tail))
    (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    (secondAcross headCmp tailCmp pair localPair agrees).term.inferredMember =
      (pair.secondChecked.pullChecked target change).term.inferredMember := by
  rw [literalReading, literalReading]
  rfl

theorem secondAcross_tree (pair : SurfaceAt source (.sigma head tail))
    (localPair : SurfaceAt target (.sigma localHead localTail))
    (agrees : Section.Compares (headCmp.sigma tailCmp) pair.member localPair.member) :
    (secondAcross headCmp tailCmp pair localPair agrees).term.ruleTree = .node .second [localPair.term.ruleTree] :=
  restorePull_tree _ _ _ _ (secondChecked_compares headCmp tailCmp pair localPair agrees)

end Across

end SurfaceAt

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
