module

public import Wormholes.BUPresentation
public import Wormholes.BUCStarCategory
public import WStar.FullEmbedding

/-!
# The double commutant is a W*-category

Its uniform norms and dagger are those of the fully faithful
embedding as singletons. Use the scope `CBUvN` for the
C*- and W*-category instances.
-/

public section

namespace Wormholes.TracePairingData.CBUvN

open scoped CBU
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

scoped instance cStarCategory : TauCeti.CStarCategory (CBUvN bordisms partitionFunction traceFolds) :=
  WStar.cStarCategory_of_embedding CBU.embedding.{0} CBU.embedding_norm

scoped instance wStarCategory : WStar.WStarCategory (CBUvN bordisms partitionFunction traceFolds) :=
  CBU.vNPresentation.category

end Wormholes.TracePairingData.CBUvN
