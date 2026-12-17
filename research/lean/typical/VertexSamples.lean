import Matching

/-!
# Common-neighborhood sampling of arbitrary vertex sets
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Filter
open scoped Classical Topology
noncomputable section
variable {n i Q : ℕ} {H : Graph n 2} {X Y : Point n} {e h q a : ℝ}

def ratio (j : ℕ) : ℝ := 1/2^j

theorem ratio_pos (j : ℕ) : 0 < ratio j := by unfold ratio; positivity

theorem ratio_double (j : ℕ) : ratio (j+j) = ratio j^2 := by
  rw [ratio,ratio,pow_add,sq]
  field_simp

def Common (Q : ℕ) (h : ℝ) (H : Graph n 2) :=
  ∀ X : Point n, X.card ≤ Q → Around h (ratio X.card*n) (nexts H X).card

theorem common_whp (Q : ℕ) (he : 0 < e) :
    WHP 2 (fun _ H => Common Q e H) := by
  have hk : 2 ≤ 2 := le_rfl
  have h := rows_whp hk (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  apply h.mono
  filter_upwards [(scale_top hk).eventually_ge_atTop 1,
    (scale_top hk).eventually_ge_atTop (1/e),
    ((scale_top hk).const_mul_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (Q:ℝ)]
      with n hr ht hQ H hH X hx
  have hp : 0 < scale 2 n := by linarith
  have hh : tol (scale 2 n) ≤ e := by
    rw [tol,inv_le_comm₀ (by positivity) he,← one_div]
    exact ht.trans (le_self_pow₀ hr (by decide : 8 ≠ 0))
  have hs := hH.single (hx.trans (Nat.le_floor hQ))
  rw [loss,show 2-1 = 1 by decide,Nat.choose_one_right,div_eq_inv_mul,← one_div] at hs
  have hm : 0 ≤ ratio X.card*n := mul_nonneg (ratio_pos _).le (Nat.cast_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1-e ≤ 1-tol (scale 2 n)) hm).trans hs.1,
    hs.2.trans (mul_le_mul_of_nonneg_right (by linarith : 1+tol (scale 2 n) ≤ 1+e) hm)⟩

theorem Common.on_vertices (h : Common Q e H) (he : 0 ≤ e) (hi : i+i ≤ Q) :
    RowsOn i univ (nexts H) (ratio i) n e := by
  intro C hC hd
  refine ⟨fun _ _ => subset_univ _,?_,?_,?_⟩
  · rw [card_univ,Fintype.card_fin]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · intro X hx
    have hx' := mem_sets.mp (hC hx)
    simpa only [hx'] using h X (by omega)
  · intro X hx Y hy hne
    rw [← nexts_union]
    have hxy := card_union_of_disjoint (hd X hx Y hy hne)
    rw [mem_sets.mp (hC hx),mem_sets.mp (hC hy)] at hxy
    simpa only [hxy,ratio_double] using (h (X ∪ Y) (by omega)).2

theorem Common.sample (h : Common Q e H) (he : 0 ≤ e) (he' : e ≤ 1)
    (hi : 0 < i) (hQ : i+i ≤ Q) (hn : 0 < n)
    (ha : 0 < a) (hs : 16*e ≤ a^2) (he₀ : e ≤ a) (U : Point n) :
    ∃ B : Point n, B.card ≤ 2*exceptions i (ratio i) a ∧
      ∀ X ∈ sets n i, Disjoint X B →
        |((U ∩ nexts H X).card:ℝ) - ratio i*U.card| ≤ 2*a*ratio i*n := by
  have hr := h.on_vertices he hQ
  have hp := ratio_pos i
  have hu (S : Point n) := hr.upper hi he he' hp (Nat.cast_pos.mpr hn) ha hs (subset_univ S)
  obtain ⟨A,hA,hu₁⟩ := hu U
  obtain ⟨B,hB,hu₂⟩ := hu Uᶜ
  refine ⟨A ∪ B,(card_union_le _ _).trans (by omega),?_⟩
  intro X hx hd
  obtain ⟨hd₁,hd₂⟩ := disjoint_union_right.mp hd
  have hc := hu₁ X hx hd₁
  have hl := hu₂ X hx hd₂
  have hx' := mem_sets.mp hx
  have hn' := (h X (by omega)).1
  rw [hx'] at hn'
  have hv : ((U ∩ nexts H X).card:ℝ) + (Uᶜ ∩ nexts H X).card = (nexts H X).card := by
    rw [← Nat.cast_add,← card_union_of_disjoint,← union_inter_distrib_right,
      union_compl,univ_inter]
    exact disjoint_iff_inter_eq_empty.mpr (by ext; simp; tauto)
  have ht : (U.card:ℝ)+Uᶜ.card = n := by
    rw [← Nat.cast_add,card_add_card_compl,Fintype.card_fin]
  obtain ⟨hlo,hhi⟩ := (show _ ∧ _ from ⟨mul_le_mul_of_nonneg_right he₀
    (mul_nonneg hp.le (Nat.cast_nonneg n)),mul_nonneg ha.le (mul_nonneg hp.le (Nat.cast_nonneg n))⟩)
  exact abs_le.mpr ⟨by linarith only [hv,hn',hl,hlo,congrArg (fun z => ratio i*z) ht],
    by linarith only [hc,hhi]⟩

end
end Typical.Links
