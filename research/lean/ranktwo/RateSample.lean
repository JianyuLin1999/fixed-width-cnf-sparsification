import RateSum

/-!
# Exponential lower bound on the avoidance probability
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

theorem series_lower (hm : 1 < m) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset (Fin n)) (a : ℝ) :
    exp (tilt p (charge m) a S.card) ≤ series m S p a := by
  induction S using Finset.induction_on_min generalizing a with
  | empty =>
    have hx : (∅ : Finset (Site n m)) ∈ sets m (∅ : Finset (Fin n)) := by
      refine mem_sets.mpr ⟨fun E he h => ?_,by simp⟩
      obtain ⟨x,y,_,rfl⟩ := edge_cases he
      exact notMem_empty _ (h (mem_insert_self _ _))
    have hw : 0 ≤ activity p a m n := by unfold activity; positivity
    simp only [card_empty,Nat.cast_zero,tilt,mul_zero,zero_mul,zero_div,sub_zero,exp_zero]
    simpa [series] using (single_le_sum (f:=fun X => activity p a m n ^ X.card)
            (fun X _ => pow_nonneg hw _) hx)
  | insert i S hi ih =>
    rw [card_insert_of_notMem (show i ∉ S from fun h => lt_irrefl i (hi _ h)),Nat.cast_add,
      Nat.cast_one]
    exact (tilt_insert hp hp' _ _ _).trans ((add_le_add (ih _)
      (mul_le_mul_of_nonneg_left (ih _) (by positivity))).trans (series_insert hi hm hp a))

theorem line_lower (X : Finset (Site n m)) (hn : 0 < n) (hm : 1 < m) (hp : 0 ≤ p)
    (he : t*L = n*(p*exp a)) :
    activity p a m n ^ X.card ≤ Profile.line (mass n m L) t X := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [←prod_const,Profile.line]
  refine prod_le_prod (fun _ _ => by unfold activity; positivity) fun i _ => ?_
  have ht : activity p a m n = t * mass n m L i := by
    unfold activity mass
    rw [←mul_div_assoc,he]
    field_simp
  rw [ht,odds]
  linarith only [Real.add_one_le_exp (t*mass n m L i)]

theorem sample (hn : 0 < n) (hm : 1 < m) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : t*L = n*(p*exp a)) :
    Dloss (network n m) univ (mass n m L) t ≤ t*L - tilt p (charge m) a n := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have htot : (∑ v, mass n m L v) = L := by
    simp only [mass,sum_const,nsmul_eq_mul,card_univ,Site,Word,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    field_simp
  have hs : exp (tilt p (charge m) a n) ≤ series m (univ : Finset (Fin n)) p a := by
    simpa using series_lower hm hp hp' (univ : Finset (Fin n)) a
  let H := network n m
  let w := mass n m L
  let F := fun X => Profile.line w t X * okay H X
  have hF : ∀ X, 0 ≤ F X := by
    intro X
    have hh := line_lower X hn hm hp he
    have hw : 0 ≤ activity p a m n := by unfold activity; positivity
    exact mul_nonneg ((pow_nonneg hw _).trans hh) (ok_nn _ _)
  have hx : exp (-(t*L - tilt p (charge m) a n)) ≤ survive H univ w t := by
    rw [survive,Profile.mean,show (∑ v, w v) = L from htot,neg_sub,sub_eq_neg_add,exp_add]
    refine mul_le_mul_of_nonneg_left (hs.trans ?_) (exp_pos _).le
    have sub : sets m (univ : Finset (Fin n)) ⊆ (univ : Finset (Site n m)).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=F) sub fun X _ _ => hF X)
    refine sum_le_sum fun X hX => ?_
    dsimp only [F,H,w]
    rw [okay,if_pos (mem_sets.mp hX).1,mul_one]
    exact line_lower _ hn hm hp he
  have hv := log_le_log (exp_pos _) hx
  rw [log_exp] at hv
  exact neg_le.mp hv

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
