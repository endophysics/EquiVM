import Tests.Reasoning.DelegateCallComposition
import Reasoning.ZeroValueMessage

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.Theory
open Tests.Reasoning.DelegateCallComposition

namespace Tests.Reasoning.DelegateCallZeroValueBridge

/-- Use the zero-transfer converse for the exact target selected at call 1.
The raw execution is checked against literal expectations in the composition fixture. -/
theorem firstChild_of_raw_success {post : AccountMap} {left : UInt256} {accrued : Substate} {output : ByteArray}
    (executed : rawFirstChild = .ok (.success (post, left, accrued) output)) (nonempty : post.isEmpty = false) :
    firstArgs.child .cancun start = (post, left, accrued, true, output) := by
  have forwarded : UInt256.ofNat (firstArgs.childGas .cancun start) = ⟨12000⟩ := rfl
  have input : start.machineState.memory.readWithPadding firstArgs.inOffset.toNat
      firstArgs.inSize.toNat = .empty := byteArray_readWithPadding_zero _ _
  unfold DelegateCall.child
  rw [selectsFixtureCode, forwarded, input]
  exact theta_zero_value_code_of_success executed nonempty

#guard (match rawFirstChild with
  | .ok (.success (post, left, accrued) output) =>
    !post.isEmpty && firstArgs.child .cancun start == (post, left, accrued, true, output)
  | _ => false)

end Tests.Reasoning.DelegateCallZeroValueBridge
