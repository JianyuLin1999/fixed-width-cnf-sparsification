import Removal

/-!
# The local load bound for both parities of link size
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Filter
open scoped Classical Topology
noncomputable section
variable {n i j t : ℕ} {R : Graph n 2} {x d f C a γ : ℝ}

theorem local_delete (R : Graph n 2) (ht : 6 ≤ t) (hx : 0 ≤ x) :
    (localSets R t x).card ≤ n*(localSets R (t-1) (4*x)).card := by
  let B := fun v : Fin n => (localSets R (t-1) (4*x)).image (insert v)
  have hs : localSets R t x ⊆ univ.biUnion B := by
    intro Y hY
    obtain ⟨hY,hd⟩ := mem_filter.mp hY
    have hy := mem_sets.mp hY
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
    have hz : (Y.erase v).card = t-1 := by rw [card_erase_of_mem hv,hy]
    refine mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr
      ⟨Y.erase v,mem_filter.mpr ⟨mem_sets.mpr hz,?_⟩,insert_erase hv⟩⟩
    have hu := remove_density (erase_subset v Y) (show Y.erase v ⊆ univ from subset_univ _)
      hy hz ht (by decide) hx hd
    have hR : R ∩ edges n 2 univ = R := inter_eq_left.mpr (fun _ _ =>
      mem_filter.mpr ⟨mem_univ _,subset_univ _⟩)
    rwa [hR] at hu
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun v (_ : v ∈ (univ:Finset (Fin n))) => show
    (B v).card ≤ (localSets R (t-1) (4*x)).card from card_image_le)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem local_even (R : Graph n 2) (l : ℕ) {u : ℝ} (hx : x ≤ u) (hf : 0 ≤ f)
    (hd : 0 ≤ d) (hr : (R.card:ℝ) ≤ d*n.choose 2)
    (he : Real.exp (f*u)*(d+Real.exp (-f)) ≤ Real.exp (-C*2)) :
    ((2*l).factorial:ℝ)*(localSets R (2*l) x).card ≤
      price C (↑(2*l:ℕ))*(n:ℝ)^(2*l) := by
  have hx' : Real.exp (f*x)*(d+Real.exp (-f)) ≤ Real.exp (-C*2) := by
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx hf)) (by positivity)
  apply (local_card hf hd hr l x).trans
  rw [mul_comm (price _ _)]
  have he' : (Real.exp (-C*2))^l = price C (↑(2*l:ℕ)) := by
    rw [← Real.exp_nat_mul,price,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    ring
  rw [← he']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' l) (by positivity)

theorem local_all (ht : 6 ≤ t) (hx : 0 ≤ x) (hf : 0 ≤ f)
    (hd : 0 ≤ d) (hr : (R.card:ℝ) ≤ d*n.choose 2) (hc : 0 ≤ C)
    (he : Real.exp (f*(4*x))*(d+Real.exp (-f)) ≤ Real.exp (-C*2)) :
    (t.factorial:ℝ)*(localSets R t x).card ≤
      ((t:ℝ)+1)*Real.exp C*price C t*(n:ℝ)^t := by
  have hv : (t:ℝ)+1 ≥ 1 := by simp
  have hp : 0 < price C t := Real.exp_pos _
  rcases Nat.even_or_odd t with h|h
  · obtain ⟨l,hl⟩ := h
    have hh : t = 2*l := by omega
    have hb := local_even R l (show x ≤ 4*x by linarith) hf hd hr he
    rw [← hh] at hb
    apply hb.trans
    rw [mul_assoc _ (price C t)]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hv (Real.one_le_exp_iff.mpr hc))
  obtain ⟨l,hl⟩ := h
  have hh : t-1 = 2*l := by omega
  have hb := local_even R l le_rfl hf hd hr he
  rw [← hh] at hb
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (local_delete R ht hx)
  rw [Nat.cast_mul] at hu
  apply (mul_le_mul_of_nonneg_left hu (fact_pos _).le).trans
  have hf' := Nat.factorial_succ (t-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hf'
  rw [hf',Nat.cast_mul]
  have hi := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (t:ℝ)*n)
  refine le_trans (le_of_eq (by ring)) (hi.trans ?_)
  have he' : price C (↑(t-1:ℕ)) = Real.exp C * price C t := by
    rw [price,price,← Real.exp_add,Nat.cast_sub (by omega),Nat.cast_one]
    congr 1
    ring
  have hn : (n:ℝ)*(n:ℝ)^(t-1) = (n:ℝ)^t := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ t)]
  rw [he']
  calc
    _ = (t:ℝ) * Real.exp C * price C t * (n*(n:ℝ)^(t-1)) := by ring
    _ ≤ _ := by rw [hn]; gcongr; simp

theorem load_all (ht : 6 ≤ t) (hx : 0 ≤ x) (hf : 0 ≤ f)
    (hd : 0 ≤ d) (hr : (R.card:ℝ) ≤ d*n.choose 2) (hc : 0 ≤ C)
    (he : Real.exp (f*(4*x))*(d+Real.exp (-f)) ≤ Real.exp (-C*2)) :
    load (localSets R t x) (edges n 2) ≤
      ((t:ℝ)+1)*Real.exp C*price C t*ideal n 2 0 t := by
  have hX (X) (h : X ∈ localSets R t x) :
      1/(2:ℝ)^(edges n 2 X).card = 1/(2:ℝ)^(t.choose 2) := by
    rw [edges_card,mem_sets.mp (mem_filter.mp h).1]
  have hh := local_all ht hx hf hd hr hc he
  rw [load,sum_congr rfl hX,sum_const,nsmul_eq_mul,ideal,volume_root (by decide : 0 < 2)]
  have hp := fact_pos t
  field_simp
  linarith

end
end Typical.Links
