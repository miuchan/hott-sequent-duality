import CubicalCanonicalUnitalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall KanPremises fullWallTarget upperWallCut upperWallFrame)
open CodeExposurePrincipalOrigin (presented)
open DependentPaths (endpointSite)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- A successful normalized composition check supplies its actual cap,
every index-dependent wall reading, and the selected boundary check.
The final emission is the unital presentation of that checked box. -/
theorem eliminateUnital_kanFull_premises {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
    {capCode : CutSource s decls} {guards : Fin arity → WrittenFace s}
    {walls : ∀ i, CutSource (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)} {read : SurfaceReading s}
    (familyAt : Forms host s.dimension decls.dimensionExtension family ambient)
    (accepted : eliminateUnital host (.compose family capCode guards walls) = some read) :
    ∃ cap sides, eliminateUnital host capCode = some cap ∧
      (∀ i, eliminateUnital host (walls i) = some (sides i)) ∧
      ∃ boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩,
        read = unitalReading boundary.result := by
  change eliminateWith host unitalReading (.compose family capCode guards walls) = _ at accepted
  rw [eliminateWith] at accepted
  change ((infer host s.dimension decls.dimensionExtension family).bind (fun expected =>
    (eliminateUnital host capCode).bind (fun cap => (allTable (fun i => eliminateUnital host (walls i))).bind
      (fun sides => CutBoundary.compose host.lexical expected cap ⟨arity, guards, sides⟩)))).map unitalReading = _ at accepted
  rw [familyAt.accepts, Option.bind_some] at accepted
  obtain ⟨raw, checked, same⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨cap, capAt, checkedWalls⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨sides, sidesAt, checkedBox⟩ := Option.bind_eq_some_iff.mp checkedWalls
  obtain ⟨boundary, recorded⟩ := (CutBoundary.compose_exact host.lexical ambient cap ⟨arity, guards, sides⟩ raw).mp checkedBox
  exact ⟨cap, sides, capAt, allTable_get sidesAt, boundary, same.symm.trans (congrArg unitalReading recorded.symm)⟩

open FormationCompiler (Derivation)

/-- A real legacy full-wall step replays through the prepared checker
when its source is accepted. The actual cap, wall table, and boundary
are recovered from that acceptance at the prepared family. -/
theorem ReplayedPrincipalRoot.kanFull_of_accepted {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
    {capCode : CutSource s decls} {guards : Fin arity → WrittenFace s}
    {walls : ∀ i, CutSource (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)} {read : SurfaceReading s}
    (familyAt : Forms host s.dimension decls.dimensionExtension (UniverseReduction.normalize family) ambient)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation n (s.dimensionCount + 1)} {upperType : Expr .formation n s.dimensionCount}
    {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face s (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension (UniverseReduction.normalize wallType)
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host s decls (UniverseReduction.normalize upperType)
      ⟨⟨_, .pull ambient.expected.form (endpointSite c true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite c true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (stable : host.lexical.conversions.RespectsUnital)
    (legacy : PrincipalRoot host (.compose family capCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType))
    (accepted : eliminateUnital host (presented (.compose family capCode guards walls)) = some read) :
    ReplayedPrincipalRoot host (.compose family capCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType) := by
  change eliminateUnital host (.compose (UniverseReduction.normalize family) (presented capCode) guards
    (fun i => presented (walls i))) = some read at accepted
  obtain ⟨_, _, capAt, wallsAt, boundary, _⟩ := eliminateUnital_kanFull_premises familyAt accepted
  exact ReplayedPrincipalRoot.kanFull familyAt capAt wallsAt boundary index full wallTypeAt upperTypeAt offered stable legacy

/-- Canonical acceptance transports to the prepared redex and yields
the same actual full-wall step in the joint origin graph. -/
theorem CanonicalFormationOrigin.kanFull_of_accepted {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
    {capCode : CutSource s decls} {guards : Fin arity → WrittenFace s}
    {walls : ∀ i, CutSource (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)} {read : SurfaceReading s}
    (familyAt : Forms host s.dimension decls.dimensionExtension (UniverseReduction.normalize family) ambient)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation n (s.dimensionCount + 1)} {upperType : Expr .formation n s.dimensionCount}
    {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face s (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension (UniverseReduction.normalize wallType)
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host s decls (UniverseReduction.normalize upperType)
      ⟨⟨_, .pull ambient.expected.form (endpointSite c true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite c true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (stable : host.lexical.conversions.RespectsUnital)
    (legacy : PrincipalRoot host (.compose family capCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType))
    (accepted : eliminateCanonicalExposure host (scriptClass (.compose family capCode guards walls)) = some read) :
    CanonicalFormationOrigin.PrincipalStep host (scriptClass (.compose family capCode guards walls))
      (scriptClass (fullWallTarget (guards index) full (walls index) wallType upperType)) := by
  obtain ⟨_, prepared, _⟩ := (eliminateCanonicalExposure_prepared_replay host (.compose family capCode guards walls)).recheck accepted
  have root := ReplayedPrincipalRoot.kanFull_of_accepted familyAt index full wallTypeAt upperTypeAt offered stable legacy prepared
  exact CanonicalFormationOrigin.principal_of_replayed_root (.root root) accepted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
