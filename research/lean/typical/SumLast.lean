import PinnedExceptions

/-!
# Identifying the insertion sum with the deletion sum over cliques
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}


theorem insert_clique {v : Fin n} :
    X ∈ layer i H ∧ v ∈ nexts H X ↔ v ∉ X ∧ insert v X ∈ layer (i+1) H := by
  have hg := split_layer (by decide : 0 < 2) H i 1 X {v}
  have hh : {v} ∈ grows H X 1 ↔ v ∈ nexts H X := by simp
  rw [hh,Finset.disjoint_singleton_right,union_singleton] at hg
  rw [hg]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  have he := uniform_layer H _ _ h.2
  rw [card_insert_of_notMem h.1] at he
  omega

theorem sum_clique_tip (H : Graph n 2) (i : ℕ) (g : Point n → Fin n → ℝ) :
    (↑(i+1:ℕ):ℝ) * (∑ X ∈ layer (i+1) H, cut g X) =
      ∑ X ∈ layer i H, ∑ v ∈ nexts H X, g X v := by
  have he (X) (hx : X ∈ layer (i+1) H) :
      (↑(i+1:ℕ):ℝ)*cut g X = ∑ v ∈ X, g (X.erase v) v := by
    rw [cut,avg,uniform_layer H _ _ hx,mul_div_cancel₀ _ (by positivity)]
  rw [mul_sum,sum_congr rfl he,sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.1.erase z.2,z.2⟩) (fun z _ => ⟨insert z.2 z.1,z.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,v⟩ hz
    obtain ⟨hx,hv⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr (insert_clique.mpr ⟨notMem_erase _ _,by rwa [insert_erase hv]⟩)
  · rintro ⟨X,v⟩ hz
    exact mem_sigma.mpr ⟨(insert_clique.mp (mem_sigma.mp hz)).2,mem_insert_self _ _⟩
  · rintro ⟨X,v⟩ hz
    simp only [insert_erase (mem_sigma.mp hz).2]
  · rintro ⟨X,v⟩ hz
    simp only [erase_insert (insert_clique.mp (mem_sigma.mp hz)).1]
  · intros; rfl

theorem short_count (hx : X.card ≤ t) (h : ℕ) : ((short h X).card:ℝ) ≤ 2^t := by
  have ht := card_filter_le X.powerset (fun Y => Y.card < h)
  rw [card_powerset] at ht
  exact_mod_cast ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hx)

theorem test_abs (hn : 0 < n) (F : Finset (Point n)) {g : Point n → Point n → ℝ}
    (hx : X.card ≤ t) (hb : 0 ≤ b) (hg : ∀ Y ∈ short h X, |g X Y| ≤ b) (v : Fin n) :
    |test H F h g X v| ≤ 2^t*(b*2^t) := by
  have h (Y) (hy : Y ∈ short h X) : |g X Y * mark H F Y v| ≤ b*2^t := by
    rw [abs_mul]
    exact mul_le_mul (hg Y hy)
      (mark_le hn F ((card_le_card (mem_short.mp hy).1).trans hx) v)
      (abs_nonneg _) hb
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (short_count hx _) (by positivity)

theorem center_total (F : Finset (Point n)) {g : Point n → Point n → ℝ}
    (hx : X.card ≤ t) (hb : 0 ≤ b) (hg : ∀ Y ∈ short h X, |g X Y| ≤ b)
    (hd : 0 ≤ d) (he : ∀ Y ∈ short h X, |center H F X Y| ≤ d) :
    |∑ v ∈ nexts H X, test H F h g X v| ≤ 2^t*(b*d) := by
  unfold test
  rw [sum_comm]
  have hh (Y) (hy : Y ∈ short h X) : |∑ v ∈ nexts H X, g X Y*mark H F Y v| ≤ b*d := by
    rw [← mul_sum,abs_mul]
    exact mul_le_mul (hg Y hy) (he Y hy) (abs_nonneg _) hb
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (short_count hx _) (by positivity)

end
end Typical.Survival
