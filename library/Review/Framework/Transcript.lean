module

public import library.Review.Framework.Oracle

@[expose] public section
namespace DriftLab

/-- One branch of the protocol, starting from the statement. The verifier
    reconstructs this prefix from the prover messages and oracle responses. -/
inductive Transcript (I M C : Type) where
  | start (statement : I)
  | next (prior : Transcript I M C) (message : M) (challenge : C)

namespace Transcript
variable {I M C : Type}

abbrev Answers (I M C : Type) (_ : Transcript I M C × M) := C

/-- A challenge is keyed by the entire prefix and the current message. -/
def point (s : Transcript I M C) (m : M) : Algo (Answers I M C) (Transcript I M C × C) :=
  .query (s,m) fun c => .done (.next s m c,c)

def read {X : Type} (init : I → X) (step : X → M → C → X) : Transcript I M C → X
  | .start i => init i
  | .next s m c => step (read init step s) m c

end Transcript
end DriftLab
