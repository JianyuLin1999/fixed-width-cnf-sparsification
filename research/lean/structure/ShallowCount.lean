import ShallowDegrees

/-!
# Charging a trace through the point removed first
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


omit [DecidableEq V] in
theorem choose_cap (hd : 0 < d) (hs : S.card ≤ 8*d*k) :
    (S.powersetCard k).card ≤ (24*d)^k := by
  let x : ℝ := 1/(8*d)
  have hx : 0 < x := by unfold x; positivity
  have hm : ∑ F ∈ S.powersetCard k, x^F.card ≤ ∑ F ∈ S.powerset, x^F.card := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    exact fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hf (F) (h : F ∈ S.powersetCard k) : x^F.card = x^k := by
    rw [(mem_powersetCard.mp h).2]
  have hp := prod_one_add (f:=fun _ : V => x) S
  simp only [prod_const] at hp
  rw [sum_congr rfl hf,sum_const,nsmul_eq_mul,←hp] at hm
  have he : (S.card : ℝ)*x ≤ k := by
    unfold x
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_one,mul_comm (k:ℝ)]
    exact_mod_cast hs
  have hl := (hm.trans (pow_le_pow_left₀ (by positivity)
      (show 1+x ≤ Real.exp x by linarith [Real.add_one_le_exp x]) _)).trans
    ((Real.exp_nat_mul x _).symm.le.trans (Real.exp_le_exp.mpr he))
  have hb : Real.exp k ≤ (3:ℝ)^k := by
    simpa using (Real.exp_nat_mul 1 k).le.trans
      (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k)
  suffices h : ((S.powersetCard k).card : ℝ) ≤ (24*d)^k by exact_mod_cast h
  refine le_of_mul_le_mul_right ((hl.trans hb).trans_eq ?_) (pow_pos hx k)
  rw [←mul_pow]
  congr 1
  unfold x
  field_simp
  ring

theorem near (ht : T ∈ layer H C (k+1)) (hv : v ∈ T) :
    T.erase v ∈ (neighbors (pairs H C k) v).powersetCard k := by
  obtain ⟨hm,hc⟩ := mem_filter.mp ht
  refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hv,hc,Nat.add_sub_cancel]⟩
  intro u hu
  obtain ⟨hne,h⟩ := mem_erase.mp hu
  have hp : ({u,v} : Finset V) ∈ pairs H C k :=
    mem_pairs.mpr ⟨by simp [hne],T,hm,hc.le,insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr hv⟩⟩
  exact mem_biUnion.mpr ⟨{u,v},mem_filter.mpr ⟨hp,by simp⟩,by simp [hne]⟩

end
end Flagship.Containers.Routing.Traces
