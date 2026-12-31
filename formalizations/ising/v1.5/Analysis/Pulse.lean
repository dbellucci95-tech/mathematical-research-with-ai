import Clock
import Spectral
namespace Kinetic
theorem pulse_descent : Pulses := pulse_from_sample single_target
theorem sampled_layers (c : Case Constant) (v : Case (fun r => ¬ Constant r)) :
    LocalRecovery := recovery_of_cases single_target c v
end Kinetic
