import LayerFinal
import LayerWeight
import LayerZeroFinal
import LayerLaws
noncomputable section
namespace Kinetic.Layer
open Ising
example : Target false := nonconstant
example : Case (fun r => ¬ Constant r) := nonconstant_case
example : Operational := main_operational
example : Horizons := main_horizons
example : Zero.Classification := Zero.classification
#print axioms Kinetic.Layer.nonconstant
#print axioms Kinetic.Layer.nonconstant_case
#print axioms Kinetic.Layer.Ops.weighted
#print axioms Kinetic.Layer.main_operational
#print axioms Kinetic.Layer.main_horizons
#print axioms Kinetic.Layer.insertion
#print axioms Kinetic.Layer.main_blocks
#print axioms Kinetic.Layer.block_injective
#print axioms Kinetic.Layer.commutant_dimension
#print axioms Kinetic.Layer.bounded_identification
#print axioms Kinetic.Layer.Zero.classification
#print axioms Kinetic.Layer.Zero.oneTag
#print axioms Kinetic.has_prefactor
#print axioms Kinetic.heat_nonconstant
#print axioms Kinetic.metropolis_nonconstant
#print Kinetic.Layer.Operational
#print Kinetic.Layer.Horizons
#print Kinetic.Layer.Zero.Classification
#check Kinetic.Layer.insertion
#check Kinetic.Layer.main_blocks
#check Kinetic.Layer.commutant_dimension
#check Kinetic.Layer.bounded_identification
end Kinetic.Layer
