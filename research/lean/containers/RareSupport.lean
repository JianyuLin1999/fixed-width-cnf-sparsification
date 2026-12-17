import ForceLaw

/-!
# A relative estimate for the cost of adding forbidden sets
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

def rare (H : Graph V) (W X : Finset V) (t c : ℝ) (s : ℕ) : Graph V :=
  W.powerset.filter fun S =>
    S.Nonempty ∧ S.card ≤ s ∧ (∃ E ∈ H, S ⊆ E) ∧ Z H W t (X ∪ S) < c^S.card * Z H W t X

theorem rare_rank (H : Graph V) (W X : Finset V) (t c : ℝ) (s : ℕ) :
    ranked (rare H W X t c s) W s := by
  intro S hs
  obtain ⟨h,hn,hk,_⟩ := mem_filter.mp hs
  exact ⟨hn,mem_powerset.mp h,hk⟩

theorem remove (ht : 0 ≤ t) (hb : Based G W) (H : Graph V) (X : Finset V) :
    Z H W t X - Z G W t ∅ ≤
      ∑ S ∈ G, chance t ^ S.card * Z H W t (X ∪ S) := by
  have h : ∀ S ∈ G, law W t (fun Y => if S ⊆ Y then okay H (X ∪ Y) else 0) =
      chance t ^ S.card * Z H W t (X ∪ S) :=
    fun S hs => pin_legal (hb S hs).2 H t X
  rw [←sum_congr (s₁ := G) rfl h,←law_sum G
    (fun S Y => if S ⊆ Y then okay H (X ∪ Y) else 0),start,Z,←law_sub']
  refine law_mono ht fun Y _ => ?_
  have hn : ∀ S ∈ G, 0 ≤ if S ⊆ Y then okay H (X ∪ Y) else 0 := by
    intro S _
    split
    · unfold okay;split <;> norm_num
    · exact le_rfl
  by_cases hy : Legal G Y
  · refine le_trans ?_ (sum_nonneg hn)
    simp only [okay,if_pos hy]
    split <;> norm_num
  · obtain ⟨S,hs,hY⟩ : ∃ S ∈ G, S ⊆ Y := by simpa [Legal] using hy
    refine le_trans ?_ (single_le_sum hn hs)
    simp [okay,hy,hY]

theorem rare_chance (ht : 0 ≤ t) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hx : Legal H X) (hs : S ∈ rare H W X t c s) :
    chance t ^ S.card ≤ 2*D H W t X := by
  obtain ⟨hw,hn,_,_,hz⟩ := mem_filter.mp hs
  have h₁ : c^S.card ≤ 1/2 := (pow_le_pow_of_le_one hc (by linarith)
    (card_pos.mpr hn : 1 ≤ S.card)).trans (by simpa using hc')
  have h₂ : Z H W t (X ∪ S) ≤ 1/2 := hz.le.trans
    ((mul_le_mul h₁ (Z_le ht _ _ _) (Z_nonneg ht _ _ _) (by norm_num)).trans_eq (by ring))
  have hh := (pin_fail ht (mem_powerset.mp hw) H X).trans (one_sub ht hx W)
  nlinarith [pow_nonneg (chance_nn ht) S.card]

end Sprinkle

end
end Flagship.Containers.Routing
