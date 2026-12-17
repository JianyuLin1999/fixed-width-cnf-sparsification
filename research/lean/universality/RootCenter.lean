import RootJoin

/-!
# Finding the next pre-embedded patch away from previous ones
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

def zoneBound (Δ L : ℕ) := (2*L+1)*(2*Δ+1)^(L+L+1)
def expansion (Δ L K D : ℕ) := (2*Δ+1)^(D+D+(L+L+1+K))

structure ReadyPatches (H : Host n) (X : Finset (Fin n)) (Δ K L D M : ℕ) (ω p : ℝ) : Prop where
  large : 2 ≤ n
  rise : 1 < ω
  rounds : (n:ℝ) ≤ ω^L
  input : H ⊆ pairs n
  degree : Deg H Δ
  density : Sufficient H ω p
  pos : 0 < p
  unit : p ≤ 1
  size : zoneBound Δ L ≤ K
  sparse : X.card * ω ≤ (n:ℝ)
  slack : X.card * K * expansion Δ L K D < n
  shrink : ((K:ℝ)+1)*ω ≤ M

theorem ReadyPatches.next (hr : ReadyPatches H X Δ K L D M ω p) (hg : against T K L M c ω p G)
    (hy : Y.card ≤ X.card * K) (hu : U.Nonempty) (hs : S.card ≤ M*U.card)
    (ht : denseArea (T \ S) K c) :
    ∃ b : Patch n, SoundPatch H G X K ω p b ∧ farFrom H D b.zone Y ∧
      b.root ∈ U ∧ b.tail ⊆ T \ S := by
  obtain ⟨o,ho⟩ := choose_center (i:=L+L+1+K) hr.input hr.degree
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hy) hr.slack)
  obtain ⟨W,hw⟩ := minimize H ω p (reach H o (L+L+1))
  have hk := reach_card hr.input hr.degree o (L+L+1)
  have hn : 0 < n := lt_of_lt_of_le (by decide) hr.large
  have h₁ := (hw.size hr.large hr.input hr.density hr.rise hr.pos hr.unit hr.rounds).trans
    ((Nat.mul_le_mul_left _ hk).trans hr.size)
  have h₂ := (hw.edges hr.large hr.density hr.rise hr.pos hr.unit hr.rounds).trans
    ((Nat.mul_le_mul (by omega : L ≤ 2*L+1) hk).trans hr.size)
  have h₃ := hw.radius hr.large hr.density hr.rise.le hr.pos h₁
  have h₄ := hw.closed hn hr.rise.le hr.pos hr.unit
  have h₅ := inner_sub H W
  have h₆ : goodShape W (innerEdges H W) K ω p :=
    ⟨h₁,h₂,inner_on H W,h₅.trans hr.input,fun _ hf => hr.density _ (hf.trans h₅)⟩
  have h₇ := hw.1 (self_reach H o _)
  obtain ⟨b,hb,he,h₈,h₉⟩ := patch_of_guarded h₇ h₄ hw.1 h₁
    (hg _ _ _ h₆ h₇ X hr.sparse U S hu hs ht)
  exact ⟨b,hb,ho.sub (he.le.trans h₃) Subset.rfl,h₈,h₉⟩

end
end Flagship.Containers.Routing.Universality.Pivot
