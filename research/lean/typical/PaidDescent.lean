import QuadraticSample

/-!
# Descending through ranks while paying at most a fixed multiple of the starting mass
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem paid_descent (ha : Uniform A j) (hj : 1 ≤ j)
    (hf : Ranked s F) (hs : s ≤ h) (hq : 0 < q) (hx : 0 < x) (hb : 0 < b)
    (hz : q*b = x*j) (hm : growth h x ^ s * mass q F ≤ x*j) :
    ∃ G, F ⊆ G ∧ Ranked s G ∧ mass q G ≤ growth h x ^ s * mass q F ∧
       avg A (fun X => flag (¬protectedBy G G (s*(2*b)) X)) ≤ s*(2*Real.exp (-2*j)) := by
  induction s generalizing F with
  | zero =>
    have he : F = ∅ := eq_empty_of_forall_notMem (fun E he => by have := hf E he; omega)
    have h₀ (X : Point n) : protectedBy F F 0 X := by
      intro C _ _
      have hh : tokens F = ∅ := eq_empty_of_forall_notMem fun z hz' => by
        have ht := (mem_token.mp hz').2
        rw [he] at ht
        exact notMem_empty _ ht
      simp [touching,hh]
    refine ⟨F,Subset.rfl,hf,by simp,?_⟩
    simp [h₀,avg,flag]
  | succ s ih =>
    have hp := growth_ge h hx
    have ht := mass_nn hq.le F
    have hh := (le_mul_of_one_le_left ht (one_le_pow₀ hp)).trans hm
    obtain ⟨D,hd,hd',hD⟩ := project_once ha hj hf hs hq hx hb hz hh
    have pg : 1 ≤ growth h x^s := one_le_pow₀ hp
    have hc : mass q F + growth h x^s * mass q D ≤ growth h x^(s+1)*mass q F := by
      apply (add_le_add_right (mul_le_mul_of_nonneg_left hd' (zero_le_one.trans pg))
        (mass q F)).trans
      rw [pow_succ]
      have hu := le_mul_of_one_le_left ht pg
      unfold growth at *
      linarith only [hu]
    obtain ⟨G,hg,hr,hw,hG⟩ := ih hd (by omega) ((le_add_of_nonneg_left ht).trans (hc.trans hm))
    refine ⟨F ∪ G,subset_union_left,hf.union (hr.mono (by omega)),
      (mass_union hq.le _ _).trans ((add_le_add_right hw _).trans hc),?_⟩
    have hl := fail_pair (fun _ h₁ h₂ => protected_union hg h₁ h₂) hD hG
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm _ (2*b),add_comm _ (2*Real.exp _)]
    exact hl

end
end Typical.Survival
