import NineCheck

/-!
# Patterns excluded by a certificate and permutation invariance
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
def Rule.ready (A : List Set9) : Rule → Prop
  | .budget _ P => P.Nonempty
  | .refund .. => True
  | .link _ P i => P ∈ A ∧ P.Nonempty ∧ i ∉ P

instance (A : List Set9) (r : Rule) : Decidable (Rule.ready A r) := by
  cases r <;> unfold Rule.ready <;> infer_instance

def Forbidden (f : Fin 9 → Finset V) (A B : List Set9) :=
  (∀ R ∈ A, Occurs f R) → (∀ R ∈ B, ¬ Occurs f R) → False

theorem System.forbid (h : System H W w T f) {A B : List Set9} {L : Rules}
    (hc : Checks L A B) (hl : ∀ r ∈ L, Rule.ready A r) :
    Forbidden f A B := by
  intro ha hb
  refine deny h hc ha hb fun r hr => ?_
  specialize hl r hr
  cases r with
  | budget => exact hl
  | refund => trivial
  | link k S i =>
    obtain ⟨hs,hp,hi⟩ := (show S ∈ A ∧ S.Nonempty ∧ i ∉ S from hl)
    exact ⟨ha S hs,hp,hi⟩

theorem System.permute (h : System H W w T f) {A B A' B' : List Set9}
    (hf : ∀ {g : Fin 9 → Finset V}, System H W w T g → Forbidden g A B)
    (p : Fin 9 → Fin 9) (hi : Injective p)
    (ha : A.map (fun s => s.image p) = A') (hb : B.map (fun s => s.image p) = B') :
    Forbidden f A' B' := by
  let e := Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩
  subst A'
  subst B'
  intro u v
  apply hf (h.rename e)
  · intro R hr
    rw [occurs_move]
    exact u _ (List.mem_map_of_mem hr)
  intro R hr
  rw [occurs_move]
  exact v _ (List.mem_map_of_mem hr)

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
