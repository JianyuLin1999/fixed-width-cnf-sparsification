import Attained

/-! Force every declared variable to appear in a genuine positive triple.
Adding clauses keeps a residual of relative size at least two thirds. -/
namespace Phase9.Visible
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]
def legal (H : Finset (Finset V)) (Z : Finset V) := ∀ e∈H,¬e⊆Z

theorem popular_pair (e : Finset V) (three : e.card=3) (R : Finset (Finset V))
    (safe : ∀ Z∈R,¬e⊆Z) : ∃ P⊆e,P.card=2 ∧ 2*R.card≤3*(R.filter (fun Z=>¬P⊆Z)).card := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp three
  let P : Finset V := {a,b}
  let Q : Finset V := {a,c}
  let T : Finset V := {b,c}
  let pay (e Z : Finset V) : ℕ := if e⊆Z then 0 else 1
  have each (Z) (hz : Z∈R) : 2 ≤ pay P Z + pay Q Z + pay T Z := by
    have h := safe Z hz
    by_cases z1 : a∈Z <;> by_cases z2 : b∈Z <;> by_cases z3 : c∈Z <;>
      simp [pay,P,Q,T,insert_subset_iff,z1,z2,z3] at *
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib] at total
  have price (D : Finset V) : (∑ Z∈R,pay D Z)=(R.filter (fun Z=>¬D⊆Z)).card := by
    unfold pay; simp [ite_not,card_filter]
  rw [price,price,price] at total
  simp only [sum_const,Nat.nsmul_eq_mul] at total
  by_cases first : 2*R.card ≤ 3*(R.filter (fun Z=>¬P⊆Z)).card
  · exact ⟨P,by simp [P,insert_subset_iff],by simp [P,ab],first⟩
  by_cases second : 2*R.card ≤ 3*(R.filter (fun Z=>¬Q⊆Z)).card
  · exact ⟨Q,by simp [Q,insert_subset_iff],by simp [Q,ac],second⟩
  exact ⟨T,by simp [T],by simp [T,bc],by omega⟩

theorem visible_extension [Fintype V] (H R : Finset (Finset V)) (non : H.Nonempty)
    (three : ∀ e∈H,e.card=3) (safe : ∀ Z∈R,legal H Z) :
    ∃ H' R' : Finset (Finset V), H⊆H' ∧ R'⊆R ∧ 2*R.card≤3*R'.card ∧
      (∀ e∈H',e.card=3) ∧ (∀ Z∈R',legal H' Z) ∧ (∀ v : V,∃ e∈H',v∈e) := by
  classical
  obtain ⟨e,he⟩ := non
  obtain ⟨P,pe,card,large⟩ := popular_pair e (three e he) R (fun Z hz=>safe Z hz e he)
  let extra := (univ \ P).image (fun v=>insert v P)
  let R' := R.filter (fun Z=>¬P⊆Z)
  refine ⟨H∪extra,R',subset_union_left,filter_subset ..,large,?_,?_,?_⟩
  · intro c hc
    rcases mem_union.mp hc with old|new
    · exact three c old
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp new
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2,card]
  · intro Z hz c hc sub
    rcases mem_union.mp hc with old|new
    · exact safe Z (mem_filter.mp hz).1 c old sub
    · obtain ⟨v,_,rfl⟩ := mem_image.mp new
      exact (mem_filter.mp hz).2 ((subset_insert ..).trans sub)
  · intro v
    by_cases yes : v∈P
    · exact ⟨e,mem_union_left _ he,pe yes⟩
    · exact ⟨insert v P,mem_union_right _ (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,yes⟩,rfl⟩),mem_insert_self ..⟩
end Phase9.Visible

namespace Phase9.Visible
open Finset Filter Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound Phase9.Assembled Phase9.Attained
open scoped Classical

/-- End-to-end variant requiring every variable to occur in the positive input.
The local sample loses at most one third of its letters. -/
def VisibleHard (u : ℕ) : Prop :=
  ∃ R H : Finset (Finset (B u)),
    R⊆level (3*u) ∧ 2*u^44≤3*R.card ∧ R.card≤u^44 ∧ (∀ e∈H,e.card=3) ∧
    (∀ v,∃ e∈H,v∈e) ∧ (∀ Z∈R,legal H Z) ∧
    (∀ t (G : Formula (Fin t × B u)), G.card≤t*u^16*density u → (∀ c∈G,c.card≤3) →
      (∀ z,models G z → models (input t H) z) →
      ((accepted G R).card:ℝ)≤(R.card:ℝ)^t*(3/(2*(u:ℝ)))^((t:ℝ)/24)) ∧
    (∀ t k (Gs : Fin k → Formula (Fin t × B u)),
      (∀ a,(Gs a).card≤t*u^16*density u) → (∀ a,∀ c∈Gs a,c.card≤3) →
      (∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z) →
      1≤(k:ℝ)*(3/(2*(u:ℝ)))^((t:ℝ)/24))

theorem eventually_visible_hard : ∀ᶠ u : ℕ in atTop, VisibleHard u := by
  classical
  filter_upwards [eventually_ge_atTop 512,Phase9.PureThin.eventually_pure_thin] with u hu thin
  obtain ⟨s8,half,den,cost⟩ := Phase9.DensityScale.parameters u hu
  have room := Phase9.SampleRoom.parameters (V:=B u) u (3*u) (by omega) (Fintype.card_fin _) s8 half
  have up : 0<u := by omega
  have U : (0:ℝ)<u := by exact_mod_cast up
  have b1 : (u:ℝ)⁻¹≤1 := (inv_le_one₀ U).mpr (by exact_mod_cast (show 1≤u by omega))
  have frac : ((u^43:ℕ):ℝ)≤(u:ℝ)⁻¹*↑(u^44) := by
    push_cast
    rw [show 44=43+1 by decide,pow_succ]
    field_simp
    rfl
  have tri : 0<(u^16).choose 3 := Nat.choose_pos ((by decide : 3≤512^16).trans (Nat.pow_le_pow_left hu 16))
  obtain ⟨R,H,lev,sz,trip,dense,res,sample,_⟩ :=
    finite_instance (B u) (3*u) (u^44) (u^43) (((u^16).choose (3*u))/u^8)
      (u:ℝ)⁻¹ (by simpa [Room] using room) thin (pow_pos up _) (by simpa [mul_assoc] using den)
      (by simpa using tri) frac (inv_pos.mpr U) b1
  have hd : (u^16).choose 3≤2*H.card := by simpa using dense
  obtain ⟨H',R',hsub,rsub,large,trip',safe,vis⟩ :=
    visible_extension H R (card_pos.mp (by omega)) trip res
  have scaled (t m : ℕ) (hm : m≤t*u^16*density u) : 4*m≤t*(level (V:=B u) 3).card := by
    calc
      _ ≤ 4*(t*u^16*density u) := Nat.mul_le_mul_left 4 hm
      _ = t*(4*density u*u^16) := by ring
      _ ≤ t*(u^16).choose 3 := Nat.mul_le_mul_left t cost
      _ = _ := by simp [level]
  have sam : Sample R' (3/(2*(u:ℝ))) := by
    intro K N kw hurt
    have old := sample K N kw hurt
    have incl : R'.filter (survives K N) ⊆ R.filter (survives K N) := filter_subset_filter _ rsub
    have leq : ((R'.filter (survives K N)).card:ℝ) ≤ _ := (show ((R'.filter (survives K N)).card:ℝ)≤((R.filter (survives K N)).card:ℝ) by exact_mod_cast card_le_card incl).trans old
    have lg : 2*(R.card:ℝ)≤3*(R'.card:ℝ) := by exact_mod_cast large
    have coeff : 3/(2*(u:ℝ))=(u:ℝ)⁻¹*(3/2) := by field_simp
    rw [coeff,mul_assoc]
    exact leq.trans (mul_le_mul_of_nonneg_left (by linarith only [lg]) (inv_pos.mpr U).le)
  have bpos : 0<3/(2*(u:ℝ)) := by positivity
  have bnd : 3/(2*(u:ℝ))≤1 := (div_le_one (by positivity)).mpr (by
    have : (512:ℝ)≤u := by exact_mod_cast hu
    linarith)
  have nn := card_pos.mp (show 0<R'.card by have := pow_pos up 44; omega)
  have dn : (level (V:=B u) 3).card ≤ 2*H'.card := by
    simpa [level] using hd.trans (Nat.mul_le_mul_left 2 (card_le_card hsub))
  refine ⟨R',H',rsub.trans lev,by simpa [sz] using large,sz ▸ card_le_card rsub,trip',vis,safe,?_,?_⟩
  · intro t G budget wid sound
    exact full_bound H' R' G trip' nn (by simpa [level] using tri) dn (scaled t _ budget) wid sound _ bpos bnd sam
  · intro t k Gs budget wid cover
    simpa using cover_size H' R' Gs trip' nn (by simpa [level] using tri) dn safe
      (fun a => scaled t _ (budget a)) wid cover _ bpos bnd sam
end Phase9.Visible
