import OverlapCycle

/-!
# Counting rows with a specified set of hits
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def marks (hb : 2 ≤ b) (z r : Word t b) :=
  univ.filter fun i => (cycle hb).meets (r i) (z i)

theorem cell_count (hb : 2 ≤ b) (z : Word t b) (J : Finset (Fin t)) (u : Fin t) :
    ∑ d, (if ((cycle hb).meets d (z u) ↔ u ∈ J) then (1:ℕ) else 0) =
      if u ∈ J then 2 else b-2 := by
  have hh := card_filter_add_card_filter_not (s:=univ) (fun d => (cycle hb).meets d (z u))
  rw [twice,card_univ,Fintype.card_fin] at hh
  by_cases h : u ∈ J
  · simp [h,twice]
  simp only [h,iff_false,if_false,sum_boole,Nat.cast_id]
  omega

theorem mark_count (hb : 2 ≤ b) (z : Word t b) (J : Finset (Fin t)) :
    (univ.filter fun r => marks hb z r = J).card = 2^J.card*(b-2)^(t-J.card) := by
  let f (u : Fin t) (d : Fin b) : ℕ :=
    if ((cycle hb).meets d (z u) ↔ u ∈ J) then 1 else 0
  have he : ∀ r, ∏ u, f u (r u) = if marks hb z r = J then 1 else 0 := by
    intro r
    unfold f
    rw [prod_boole]
    simp [Finset.ext_iff,marks]
  have h₀ := (Fintype.prod_sum f).symm
  simp_rw [he] at h₀
  simp only [sum_boole,Nat.cast_id] at h₀
  rw [h₀]
  unfold f
  simp_rw [cell_count]
  rw [←prod_sdiff (subset_univ J)]
  rw [prod_congr rfl (g:=fun _ => b-2) (fun _ h => if_neg (mem_sdiff.mp h).2),
    prod_congr (s₁:=J) rfl (g:=fun _ => 2) (fun _ h => if_pos h)]
  simp [card_sdiff_of_subset (subset_univ J),mul_comm]

def sphere (t b s : ℕ) := t.choose s * 2^s * (b-2)^(t-s)

theorem sphere_size (hb : 2 ≤ b) (z : Word t b) (s : ℕ) :
    (univ.filter fun r => (cycle hb).score r z = s).card = sphere t b s := by
  have h := sum_card_fiberwise_eq_card_filter univ (univ.powersetCard s) (marks hb z)
  have he : (∑ J ∈ univ.powersetCard s,
      (univ.filter fun r => marks hb z r = J).card) =
      ∑ _J ∈ (univ : Finset (Fin t)).powersetCard s, 2^s*(b-2)^(t-s) := by
    exact sum_congr rfl fun J hj => by rw [mark_count,(mem_powersetCard.mp hj).2]
  rw [he] at h
  simpa [mem_powersetCard,marks,Palette.score,card_powersetCard,sphere,mul_assoc] using! h.symm

end
end Flagship.Binary.Multiplicity
