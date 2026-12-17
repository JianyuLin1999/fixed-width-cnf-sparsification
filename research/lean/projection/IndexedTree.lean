import UpperCost
import UpperBridge
import TreeInterface

/-!
# Exact partitions at every positive input size

The conversions in this file are adapted from UpperBridge.lean
in fixed-width-cnf-sparsification v1.2.0, Apache 2.0.
This version retains the index of the accepting leaf and the exact
bound on the number of leaves, with no prefactor.
-/
namespace Robust.Upper.Original
open Phase3.StandardModel Groundwork.Sparsify SparsificationLemma ExactWidth.Upper

private def forget {n : ℕ} (l : Fin n × Bool) : PLit := (l.1.val, l.2)
private noncomputable def encC {n : ℕ} (c : Clause (Fin n)) : PCl := c.toList.map forget
private noncomputable def encF {n : ℕ} (F : Formula (Fin n)) : PFml := F.toList.map encC

private def idx {n : ℕ} (hn : 0<n) (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt _ hn⟩
private def decL {n : ℕ} (hn : 0<n) (l : PLit) : Fin n × Bool := (idx hn l.1, l.2)
private def decC {n : ℕ} (hn : 0<n) (c : PCl) : Clause (Fin n) := (c.map (decL hn)).toFinset
private def decF {n : ℕ} (hn : 0<n) (L : PFml) : Formula (Fin n) := (L.map (decC hn)).toFinset
private def liftAssignment {n : ℕ} (hn : 0<n) (v : Fin n → Bool) : ℕ → Bool := fun i => v (idx hn i)

private theorem enc_width {k n : ℕ} (F : Formula (Fin n))
    (hne : (∅ : Clause (Fin n)) ∉ F) (hw : ∀ c∈F, c.card≤k) : IsKCNF k n (encF F) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨C, hC, rfl⟩
  have mem := Finset.mem_toList.mp hC
  refine ⟨?_, by simpa [encC] using hw C mem, ?_⟩
  · intro eq
    have ch : C=∅ := by simpa [encC] using eq
    exact hne (ch ▸ mem)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨l',_,rfl⟩
    exact l'.1.isLt

private theorem round_lit {n : ℕ} (hn : 0<n) (l : Fin n × Bool) : decL hn (forget l) = l := by
  rcases l with ⟨i,b⟩
  simp [decL, forget, idx, Nat.mod_eq_of_lt i.isLt]

private theorem enc_sat {n : ℕ} (hn : 0<n) (F : Formula (Fin n)) (v : Fin n→Bool) :
    models F v ↔ Sat (liftAssignment hn v) (encF F) := by
  constructor
  · intro h C mem
    rcases List.mem_map.mp mem with ⟨c, hc, rfl⟩
    obtain ⟨l,hl,hv⟩ := h c (Finset.mem_toList.mp hc)
    refine ⟨forget l, List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl,rfl⟩, ?_⟩
    change v (decL hn (forget l)).1 = (decL hn (forget l)).2
    simpa only [round_lit] using hv
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h (encC c) (List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩)
    rcases List.mem_map.mp hl with ⟨l', hl',rfl⟩
    change v (decL hn (forget l')).1 = (decL hn (forget l')).2 at hv
    exact ⟨l', Finset.mem_toList.mp hl', by simpa only [round_lit] using hv⟩

private theorem dec_sat {n : ℕ} (hn : 0<n) (L : PFml) (v : Fin n→Bool) :
    models (decF hn L) v ↔ Sat (liftAssignment hn v) L := by
  constructor
  · intro h C hc
    obtain ⟨l,hl,hv⟩ := h (decC hn C) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨C,hc,rfl⟩))
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    exact ⟨l',hl',hv⟩
  · intro h c hc
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨l,hl,hv⟩ := h C hC
    exact ⟨decL hn l,List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩),hv⟩

private theorem dec_width {k n : ℕ} (hn : 0<n) {L : PFml} (ok : IsKCNF k n L) :
    ∀ c∈decF hn L, c.card≤k := by
  intro c hc
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  exact (List.toFinset_card_le _).trans (by simpa using (ok C hC).2.1)

private theorem dec_occ {k n : ℕ} (hn : 0<n) {L : PFml} (ok : IsKCNF k n L)
    (l : Fin n × Bool) : literalCount (decF hn L) l ≤ occN L l.1.val := by
  let V := PaddedDescent.F.Mark.occ L l.1.val
  have sub : ((decF hn L).filter fun c => l∈c) ⊆ (V.map (decC hn)).toFinset := by
    intro c hc
    obtain ⟨hc,hl⟩ := Finset.mem_filter.mp hc
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨L', hL',he⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    have less := (ok C hC).2.2 L' hL'
    have first := congrArg (fun t : Fin n × Bool => t.1.val) he
    have varEq : L'.1=l.1.val := by simpa [decL,idx,Nat.mod_eq_of_lt less] using first
    have inOcc : C∈V := List.mem_filter.mpr ⟨hC,List.any_eq_true.mpr
      ⟨L',hL',by simpa using varEq⟩⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨C,inOcc,rfl⟩)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by simp [V,occN]))

private theorem dec_nonempty {k n : ℕ} (hn : 0<n) {L : PFml} (ok : IsKCNF k n L)
    (c : Clause (Fin n)) (hc : c ∈ decF hn L) : c.Nonempty := by
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil C (ok _ hC).1
  exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩)⟩

private theorem output_cost {k n D : ℕ} (hn : 0<n) {L : PFml} (ok : IsKCNF k n L)
    (ho : ∀ v, occN L v ≤ D) : (decF hn L).card ≤ 2*n*D := by
  classical
  let U := decF hn L
  let A := fun l : Fin n × Bool => U.filter fun c => l ∈ c
  have hc : U ⊆ Finset.univ.biUnion A := by
    intro c h
    obtain ⟨l,hl⟩ := dec_nonempty hn ok c h
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨h,hl⟩⟩
  refine (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans ?_)
  have ha (l) : (A l).card ≤ D := (dec_occ hn ok l).trans (ho _)
  refine (Finset.sum_le_sum (fun l _ => ha l)).trans ?_
  simp [mul_comm]

private theorem exact_partition {n : ℕ} (hn : 0 < n) (F : Formula (Fin n))
    (fs : List PFml) (h : ∀ b, ExactlyOne b (encF F) fs) :
    Partition F (fun i => decF hn (fs.get i)) := by
  have h₁ (v : Fin n → Bool) (i : Fin fs.length) (hi : models (decF hn (fs.get i)) v) :
      models F v := by
    rw [enc_sat hn]
    by_contra he
    exact (h (liftAssignment hn v)).2 he _ (fs.get_mem i) ((dec_sat hn _ v).mp hi)
  constructor
  · intro v
    constructor
    · intro hv
      obtain ⟨i,hi,_⟩ := (h (liftAssignment hn v)).1 ((enc_sat hn F v).mp hv)
      exact ⟨i,(dec_sat hn _ v).mpr hi⟩
    rintro ⟨i,hi⟩
    exact h₁ v i hi
  intro v i j hi hj
  obtain ⟨u,_,hu⟩ := (h (liftAssignment hn v)).1 ((enc_sat hn F v).mp (h₁ v i hi))
  exact (hu i ((dec_sat hn _ v).mp hi)).trans (hu j ((dec_sat hn _ v).mp hj)).symm

theorem uniform_tree (k : ℕ) (hk : 2 ≤ k) : Tree k := by
  classical
  obtain ⟨b,δ,hb,hd,choice⟩ := simultaneous_cost k hk
  refine ⟨2*b,δ,by positivity,hd,?_⟩
  intro ε he he' n hn F hw
  by_cases hh : ∅ ∈ F
  · refine ⟨0,fun i => Fin.elim0 i,?_,⟨?_,fun _ i => Fin.elim0 i⟩,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
    · rw [Nat.cast_zero]
      exact Real.rpow_nonneg (by norm_num) _
    intro x
    simp only [Fin.exists_fin_zero,iff_false]
    intro h
    obtain ⟨l,hl,_⟩ := h _ hh
    simp at hl
  obtain ⟨α,ha,hr,hc⟩ := choice ε he he'
  obtain ⟨fs,hfs,hsize,hs,ho⟩ := upstream_tree k n α (encF F) hk ha (enc_width F hh hw)
  refine ⟨fs.length,fun i => decF hn (fs.get i),?_,exact_partition hn F fs hs,
    fun i => dec_width hn (hfs _ (fs.get_mem i)).1,?_⟩
  · exact hsize.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)))
  intro i
  have hd' := output_cost hn (hfs _ (fs.get_mem i)).1 (ho _ (fs.get_mem i))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hd'
  push_cast at h₁
  unfold ExactWidth.Optimum.profile at hc
  exact h₁.trans ((mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2*n)).trans
    (le_of_eq (by ring)))

end Robust.Upper.Original
