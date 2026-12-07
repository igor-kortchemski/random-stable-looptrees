module

public import Looptrees.Defs
public import Looptrees.Proofs.Corollary1_3AuxFace

/-!
# Corollary 1.3, auxiliary: geometry of a dissection and of its dual tree

Combinatorial facts about a dissection `D` of the `(n+1)`-gon, through the library's interval
description of its dual tree (`Internal.Span D`: the edges of `D`, in coordinates cut after the
root side; `Internal.kids`: the maximal sub-spans; `Internal.spanTree`: the dual tree):

* separation: an edge of `D` leaving the open interval of a span ends in its closed interval;
* the addresses of the spans in the dual tree, and the positions `cyclePosition` used by the
  distance formula of `Loop′`;
* the corners of a face and the application of the abstract per-face estimate
  `face_estimate` (`face_bound`).
-/

@[expose] public section

open BGW BGW.Looptrees BGW.Combinatorics.Dissection BGW.Combinatorics.Dissection.Internal

namespace Looptrees.Proofs.Corollary1_3

variable {n : ℕ} {D : PolygonDissection n}

theorem span_lo_lt_hi (P : Span D) : lo P < hi P := P.2.1

theorem span_ext' {P Q : Span D} (h1 : lo P = lo Q) (h2 : hi P = hi Q) : P = Q :=
  Subtype.ext (Prod.ext h1 h2)

theorem not_interleave (P Q : Span D) (h1 : lo P < lo Q) (h2 : lo Q < hi P)
    (h3 : hi P < hi Q) : False :=
  no_interleave_v h1 h2 h3 P.2.2 Q.2.2

theorem cutVertex_sub_one (v : Fin (n + 1)) : cutVertex (v - 1) = v := sub_add_cancel v 1

theorem cutVertex_injective' : Function.Injective (cutVertex : Fin (n + 1) → Fin (n + 1)) :=
  cutVertex_injective n

theorem adj_iff {u v : Fin (n + 1)} :
    (dissectionGraph D).Adj u v ↔ u ≠ v ∧ IsEdge D s(u, v) := by
  rw [dissectionGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

/-- Adjacency in the dissection graph, in cut coordinates: the two vertices are the endpoints of
a span. -/
theorem adj_cut_iff {a b : Fin (n + 1)} :
    (dissectionGraph D).Adj (cutVertex a) (cutVertex b) ↔
      ∃ Q : Span D, (lo Q = a ∧ hi Q = b) ∨ (lo Q = b ∧ hi Q = a) := by
  rw [adj_iff]
  constructor
  · rintro ⟨hne, he⟩
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨(a, b), h, he⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(b, a), h, by rwa [Sym2.eq_swap]⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨Q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · subst h1 h2
      exact ⟨fun h => (span_lo_lt_hi Q).ne (cutVertex_injective' h), Q.2.2⟩
    · subst h1 h2
      exact ⟨fun h => (span_lo_lt_hi Q).ne' (cutVertex_injective' h),
        by rw [Sym2.eq_swap]; exact Q.2.2⟩

theorem span_adj (Q : Span D) :
    (dissectionGraph D).Adj (cutVertex (lo Q)) (cutVertex (hi Q)) :=
  adj_cut_iff.mpr ⟨Q, Or.inl ⟨rfl, rfl⟩⟩

/-- Separation: an edge leaving the open interval of a span ends in its closed interval. -/
theorem sep (P : Span D) {a b : Fin (n + 1)}
    (h : (dissectionGraph D).Adj (cutVertex a) (cutVertex b))
    (h1 : lo P < a) (h2 : a < hi P) : lo P ≤ b ∧ b ≤ hi P := by
  obtain ⟨Q, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩ := adj_cut_iff.mp h
  · have hab : a < b := hq1 ▸ hq2 ▸ span_lo_lt_hi Q
    refine ⟨(h1.trans hab).le, ?_⟩
    by_contra hb
    exact not_interleave P Q (hq1 ▸ h1) (hq1 ▸ h2) (hq2 ▸ lt_of_not_ge hb)
  · have hba : b < a := hq1 ▸ hq2 ▸ span_lo_lt_hi Q
    refine ⟨?_, (hba.trans h2).le⟩
    by_contra hb
    exact not_interleave Q P (hq1 ▸ lt_of_not_ge hb) (hq2 ▸ h1) (hq2 ▸ h2)

/-! ### Addresses -/

variable (hn : 2 ≤ n)

/-- The address, in the dual tree, of a span. -/
noncomputable def addr (Q : Span D) : (spanTree (top hn D)).Vertex :=
  (topVertexEquiv hn D).symm Q

theorem spanAt_addr (Q : Span D) : spanAt (top hn D) (addr hn Q).1 = some Q := by
  have h := spanAt_eq_spanVertexEquiv (top hn D) (addr hn Q)
  rw [h]
  congr 1
  exact (topVertexEquiv hn D).apply_symm_apply Q

theorem addr_topVertexEquiv (u : (spanTree (top hn D)).Vertex) :
    addr hn (topVertexEquiv hn D u) = u :=
  (topVertexEquiv hn D).symm_apply_apply u

theorem eq_addr_of_spanAt {Q : Span D} {a : List ℕ} (h : spanAt (top hn D) a = some Q) :
    a = (addr hn Q).1 := by
  obtain ⟨b, _, hb⟩ := existsUnique_spanAt (top hn D) Q (span_inside_top hn D Q)
  exact (hb a h).trans (hb _ (spanAt_addr hn Q)).symm

theorem prefix_iff_inside (Q R : Span D) :
    (addr hn Q).1 <+: (addr hn R).1 ↔ inside R Q := by
  constructor
  · rintro ⟨r, hr⟩
    have h := spanAt_addr hn R
    rw [← hr, spanAt_append, spanAt_addr] at h
    exact inside_of_spanAt (by simpa using h)
  · intro h
    obtain ⟨r, hr, _⟩ := existsUnique_spanAt Q R h
    refine ⟨r, eq_addr_of_spanAt hn ?_⟩
    rw [spanAt_append, spanAt_addr]
    simpa using hr

theorem childCount_addr (Q : Span D) :
    childCount (spanTree (top hn D)) (addr hn Q).1 = (kids Q).length := by
  rw [childCount, fringe?_spanTree, spanAt_addr]
  simp [PlaneTree.rootDegree, children_spanTree]

theorem addr_injective : Function.Injective (addr hn : Span D → _) :=
  (topVertexEquiv hn D).symm.injective

theorem width_le_of_inside {R Q : Span D} (h : inside R Q) : width R ≤ width Q := by
  have h1 := Fin.le_def.mp h.1
  have h2 := Fin.le_def.mp h.2
  unfold width
  omega

/-! ### Unit spans and the map `ψ` -/

/-- The unit span `[a, a+1]` (cut coordinates). -/
def unitSpan' (a : Fin (n + 1)) (ha : a.val < n) : Span D :=
  ⟨(a, a + 1), by
    show a < a + 1
    rw [Fin.lt_def, Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp; omega))]
    omega, Or.inl ⟨cutVertex a, rfl⟩⟩

theorem lo_unitSpan' (a : Fin (n + 1)) (ha : a.val < n) : lo (unitSpan' (D := D) a ha) = a := rfl

theorem hi_unitSpan'_val (a : Fin (n + 1)) (ha : a.val < n) :
    (hi (unitSpan' (D := D) a ha)).val = a.val + 1 := by
  change (a + 1 : Fin (n + 1)).val = a.val + 1
  rw [Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp; omega))]

/-- The span attached to a cut coordinate: the unit span starting there, or the top span at the
last coordinate. -/
noncomputable def psi (a : Fin (n + 1)) : Span D :=
  if h : a.val < n then unitSpan' a h else top hn D

theorem cyclePosition_eq_zero (P R : Span D) (h : ¬inside R P ∨ R = P) :
    cyclePosition (addr hn P).1 (addr hn R).1 = 0 := by
  rcases h with h | rfl
  · unfold cyclePosition
    split_ifs with h'
    · exact (h ((prefix_iff_inside hn P R).mp h')).elim
    · rfl
  · simp [cyclePosition]

theorem cyclePosition_eq_of_kid (P R : Span D) (j : ℕ) (hj : j < (kids P).length)
    (hR : inside R (kids P)[j]) :
    cyclePosition (addr hn P).1 (addr hn R).1 = j + 1 := by
  have hK : (kids P)[j] ∈ kids P := List.getElem_mem hj
  have hKP := (mem_kids.mp hK).2.1
  have hRP : inside R P := ⟨hKP.1.trans hR.1, hR.2.trans hKP.2⟩
  have hne : R ≠ P := by
    intro h
    have h1 := width_le_of_inside hR
    have h2 := kid_width_lt hK
    rw [h] at h1
    omega
  obtain ⟨r, hr⟩ := (prefix_iff_inside hn P R).mpr hRP
  cases r with
  | nil =>
    simp only [List.append_nil] at hr
    exact (hne (addr_injective hn (Subtype.ext hr.symm))).elim
  | cons i r =>
    have hs := spanAt_addr hn R
    rw [← hr, spanAt_append, spanAt_addr] at hs
    simp only [Option.bind_some, spanAt] at hs
    obtain ⟨K', hK', hsK'⟩ := Option.bind_eq_some_iff.mp hs
    have hRK' := inside_of_spanAt hsK'
    have hK'mem : K' ∈ kids P := List.mem_of_getElem? hK'
    obtain ⟨Q, _, hQ⟩ := existsUnique_kid_containing hRP hne
    have he : K' = (kids P)[j] := (hQ K' ⟨hK'mem, hRK'⟩).trans (hQ _ ⟨hK, hR⟩).symm
    have hi : i < (kids P).length := (List.getElem?_eq_some_iff.mp hK').1
    have hij : i = j := by
      have h1 : (kids P)[i] = K' := (List.getElem?_eq_some_iff.mp hK').2
      exact ((nodup_kids P).getElem_inj_iff).mp (h1.trans he)
    subst hij
    unfold cyclePosition
    rw [← hr]
    simp

/-! ### Corners of a face -/

theorem face_corners (P : Span D) (hP : 1 < width P) :
    ∃ c : ℕ → ℕ, (∀ i j, i < j → j ≤ (kids P).length → c i < c j) ∧ c 0 = (lo P).val ∧
      c (kids P).length = (hi P).val ∧
      ∀ j (hj : j < (kids P).length),
        (lo (kids P)[j]).val = c j ∧ (hi (kids P)[j]).val = c (j + 1) := by
  obtain ⟨b, hb, hb0, hbl, hbk⟩ := kids_chain P hP
  refine ⟨fun i => if h : i < (kids P).length + 1 then (b ⟨i, h⟩).val else 0, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    simp only [show i < (kids P).length + 1 by omega, show j < (kids P).length + 1 by omega,
      dite_true]
    exact Fin.lt_def.mp (hb (Fin.lt_def.mpr hij))
  · simp only [show 0 < (kids P).length + 1 by omega, dite_true]
    rw [← hb0]
    rfl
  · simp only [show (kids P).length < (kids P).length + 1 by omega, dite_true]
    rw [← hbl]
    rfl
  · intro j hj
    have h := hbk ⟨j, hj⟩
    simp only [List.get_eq_getElem] at h
    simp only [show j < (kids P).length + 1 by omega, show j + 1 < (kids P).length + 1 by omega,
      dite_true]
    exact ⟨congrArg (fun x => x.val) (congrArg Prod.fst h),
      congrArg (fun x => x.val) (congrArg Prod.snd h)⟩

section Face

variable {hn} (P : Span D) (hP : 1 < width P)

/-- The corners `c 0 < c 1 < ⋯ < c k` of the face of `P` (cut coordinates). -/
noncomputable def cN : ℕ → ℕ := Classical.choose (face_corners P hP)

theorem cN_lt {i j : ℕ} (hij : i < j) (hj : j ≤ (kids P).length) : cN P hP i < cN P hP j :=
  (Classical.choose_spec (face_corners P hP)).1 i j hij hj

theorem cN_zero : cN P hP 0 = (lo P).val := (Classical.choose_spec (face_corners P hP)).2.1

theorem cN_last : cN P hP (kids P).length = (hi P).val :=
  (Classical.choose_spec (face_corners P hP)).2.2.1

theorem cN_kid (j : ℕ) (hj : j < (kids P).length) :
    (lo (kids P)[j]).val = cN P hP j ∧ (hi (kids P)[j]).val = cN P hP (j + 1) :=
  (Classical.choose_spec (face_corners P hP)).2.2.2 j hj

theorem cN_inj {i j : ℕ} (hi : i ≤ (kids P).length) (hj : j ≤ (kids P).length)
    (h : cN P hP i = cN P hP j) : i = j := by
  by_contra h'
  rcases lt_or_gt_of_ne h' with h'' | h''
  · have := cN_lt P hP h'' hj; omega
  · have := cN_lt P hP h'' hi; omega

theorem cN_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ (kids P).length) :
    cN P hP i ≤ cN P hP j := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · rw [h]
  · exact (cN_lt P hP h hj).le

/-- Corner of the face of `P`, in cut coordinates. -/
def IsCornerCut (x : Fin (n + 1)) : Prop := ∃ i ≤ (kids P).length, cN P hP i = x.val

/-- A vertex that is not a corner of the face of `P` lies outside `P`, or strictly inside the
interval of a child of `P`. -/
theorem region (x : Fin (n + 1)) (hx : ¬IsCornerCut P hP x) :
    (x.val < (lo P).val ∨ (hi P).val < x.val) ∨
      ∃ j < (kids P).length, cN P hP j < x.val ∧ x.val < cN P hP (j + 1) := by
  by_cases h0 : x.val < (lo P).val
  · exact Or.inl (Or.inl h0)
  by_cases h1 : (hi P).val < x.val
  · exact Or.inl (Or.inr h1)
  right
  rw [← cN_zero P hP] at h0
  rw [← cN_last P hP] at h1
  let j := Nat.findGreatest (fun i => cN P hP i ≤ x.val) (kids P).length
  have hj : cN P hP j ≤ x.val :=
    Nat.findGreatest_spec (P := fun i => cN P hP i ≤ x.val) (Nat.zero_le _) (by omega)
  have hjk : j ≤ (kids P).length := Nat.findGreatest_le _
  have hjk' : j < (kids P).length := by
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · exfalso
      apply hx
      exact ⟨(kids P).length, le_rfl, by rw [h] at hj; omega⟩
    · exact h
  refine ⟨j, hjk', ?_, ?_⟩
  · rcases Nat.eq_or_lt_of_le hj with h | h
    · exact (hx ⟨j, hjk, h⟩).elim
    · exact h
  · have := Nat.findGreatest_is_greatest (P := fun i => cN P hP i ≤ x.val)
      (show j < j + 1 by omega) (by omega)
    simpa using this

/-- Position of the span attached to a cut coordinate on the cycle of `P`. -/
noncomputable def posC (x : Fin (n + 1)) : ℕ :=
  cyclePosition (addr hn P).1 (addr hn (psi (D := D) hn x)).1

theorem posC_outer (x : Fin (n + 1)) (hx : x.val < (lo P).val ∨ (hi P).val ≤ x.val) :
    posC (hn := hn) P x = 0 := by
  unfold posC
  apply cyclePosition_eq_zero
  unfold psi
  split_ifs with h
  · left
    rintro ⟨h1, h2⟩
    have h1' := Fin.le_def.mp h1
    have h2' := Fin.le_def.mp h2
    rw [hi_unitSpan'_val] at h2'
    rw [lo_unitSpan'] at h1'
    omega
  · by_cases ht : inside (top hn D) P
    · right
      have h1 := Fin.le_def.mp ht.1
      have h2 := Fin.le_def.mp ht.2
      have hlo : lo P = lo (top hn D) := Fin.ext (by simp [top, lo] at h1 ⊢; omega)
      have hhi : hi P = hi (top hn D) := Fin.ext (by
        simp [top, hi] at h2 ⊢; have := (hi P).isLt; omega)
      exact span_ext' hlo.symm hhi.symm
    · exact Or.inl ht

theorem posC_kid (x : Fin (n + 1)) (j : ℕ) (hj : j < (kids P).length)
    (h1 : cN P hP j ≤ x.val) (h2 : x.val < cN P hP (j + 1)) :
    posC (hn := hn) P x = j + 1 := by
  have hk := cN_kid P hP j hj
  have hx : x.val < n := by
    have := (hi (kids P)[j]).isLt
    omega
  unfold posC psi
  rw [dite_eq_left hx]
  apply cyclePosition_eq_of_kid hn P _ j hj
  constructor
  · rw [Fin.le_def, lo_unitSpan']; omega
  · rw [Fin.le_def, hi_unitSpan'_val]; omega

/-- An edge between two corners is the base `P` or a child of `P`. -/
theorem corner_span (Q : Span D) {i i' : ℕ} (hik : i ≤ (kids P).length)
    (hi' : i' ≤ (kids P).length)
    (hlo : (lo Q).val = cN P hP i) (hhi : (hi Q).val = cN P hP i') :
    (i = 0 ∧ i' = (kids P).length ∧ Q = P) ∨
      (i' = i + 1 ∧ ∃ h : i < (kids P).length, Q = (kids P)[i]) := by
  have hlt : (lo Q).val < (hi Q).val := Fin.lt_def.mp (span_lo_lt_hi Q)
  rw [hlo, hhi] at hlt
  have hii' : i < i' := by
    by_contra h
    have := cN_mono P hP (not_lt.mp h) hik
    omega
  have hQP : inside Q P := by
    constructor
    · rw [Fin.le_def, hlo, ← cN_zero P hP]; exact cN_mono P hP (Nat.zero_le _) hik
    · rw [Fin.le_def, hhi, ← cN_last P hP]; exact cN_mono P hP hi' le_rfl
  by_cases hQ : Q = P
  · left
    rw [hQ] at hlo hhi
    refine ⟨cN_inj P hP hik (Nat.zero_le _) (by rw [← hlo, cN_zero]),
      cN_inj P hP hi' le_rfl (by rw [← hhi, cN_last]), hQ⟩
  · right
    obtain ⟨K, ⟨hK, hQK⟩, _⟩ := existsUnique_kid_containing hQP hQ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hK
    have hk := cN_kid P hP j hj
    have h1 := Fin.le_def.mp hQK.1
    have h2 := Fin.le_def.mp hQK.2
    rw [hk.1, hlo] at h1
    rw [hk.2, hhi] at h2
    have hji : j ≤ i := by
      by_contra h; have := cN_lt P hP (not_le.mp h) (by omega); omega
    have hi'j : i' ≤ j + 1 := by
      by_contra h; have := cN_lt P hP (not_le.mp h) hi'; omega
    have hij : i = j := by omega
    subst hij
    refine ⟨by omega, hj, span_ext' (Fin.ext ?_) (Fin.ext ?_)⟩
    · rw [hlo, hk.1]
    · rw [hhi, hk.2]; congr 1; omega

/-- Neighbours of a non-corner that are corners. -/
theorem corner_nbr {x y : Fin (n + 1)} (hy : IsCornerCut P hP y)
    (h : (dissectionGraph D).Adj (cutVertex x) (cutVertex y)) :
    ((x.val < (lo P).val ∨ (hi P).val < x.val) →
      y.val = cN P hP 0 ∨ y.val = cN P hP (kids P).length) ∧
    (∀ j < (kids P).length, cN P hP j < x.val → x.val < cN P hP (j + 1) →
      y.val = cN P hP j ∨ y.val = cN P hP (j + 1)) := by
  obtain ⟨i, hi, hiy⟩ := hy
  constructor
  · intro hout
    by_contra hne
    rw [not_or] at hne
    have h0 := cN_mono P hP (Nat.zero_le i) hi
    have h1 := cN_mono P hP hi le_rfl
    have hs := sep P h.symm (Fin.lt_def.mpr (by rw [← cN_zero P hP]; omega))
      (Fin.lt_def.mpr (by rw [← cN_last P hP]; omega))
    have := Fin.le_def.mp hs.1
    have := Fin.le_def.mp hs.2
    omega
  · intro j hj hjx hxj
    have hk := cN_kid P hP j hj
    have hs := sep (kids P)[j] h (Fin.lt_def.mpr (by rw [hk.1]; omega))
      (Fin.lt_def.mpr (by rw [hk.2]; omega))
    have h1 := Fin.le_def.mp hs.1
    have h2 := Fin.le_def.mp hs.2
    rw [hk.1] at h1
    rw [hk.2] at h2
    rw [← hiy] at h1 h2 ⊢
    have hji : j ≤ i := by
      by_contra h; have := cN_lt P hP (not_le.mp h) (by omega); omega
    have hij : i ≤ j + 1 := by
      by_contra h; have := cN_lt P hP (not_le.mp h) hi; omega
    rcases Nat.eq_or_lt_of_le hji with h | h
    · left; rw [h]
    · right; congr 1; omega

theorem kid_inner {x : Fin (n + 1)} {j : ℕ} (hj : j < (kids P).length)
    (h1 : cN P hP j < x.val) (h2 : x.val < cN P hP (j + 1)) :
    (lo P).val < x.val ∧ x.val < (hi P).val := by
  have a := cN_mono P hP (Nat.zero_le j) hj.le
  have b := cN_mono P hP (show j + 1 ≤ (kids P).length by omega) le_rfl
  rw [cN_zero] at a
  rw [cN_last] at b
  omega

theorem kid_unique {x : Fin (n + 1)} {j j' : ℕ} (hj : j < (kids P).length)
    (hj' : j' < (kids P).length)
    (h1 : cN P hP j ≤ x.val) (h2 : x.val < cN P hP (j + 1))
    (h1' : cN P hP j' ≤ x.val) (h2' : x.val < cN P hP (j' + 1)) : j = j' := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have := cN_mono P hP (show j + 1 ≤ j' by omega) hj'.le; omega
  · have := cN_mono P hP (show j' + 1 ≤ j by omega) hj.le; omega

open Classical in
/-- The index of a corner. -/
noncomputable def cornerIdx (x : Fin (n + 1)) : ℕ :=
  if h : IsCornerCut P hP x then Nat.find h else 0

theorem cornerIdx_eq {x : Fin (n + 1)} {i : ℕ} (hi : i ≤ (kids P).length)
    (hx : cN P hP i = x.val) : cornerIdx P hP x = i := by
  classical
  have h : IsCornerCut P hP x := ⟨i, hi, hx⟩
  rw [cornerIdx, dite_eq_left h]
  have hs := Nat.find_spec h
  exact cN_inj P hP hs.1 hi (hs.2.trans hx.symm)

open Classical in
/-- The per-face estimate for the face of an internal span `P`, along a geodesic of the
dissection. -/
theorem face_bound (p : ℕ → Fin (n + 1)) (m : ℕ)
    (hadj : ∀ i < m, (dissectionGraph D).Adj (p i) (p (i + 1)))
    (hgeo : ∀ i j, i ≤ j → j ≤ m → (dissectionGraph D).dist (p i) (p j) = j - i) :
    cycleDist ((kids P).length + 1) (posC (hn := hn) P (p 0 - 1)) (posC (hn := hn) P (p m - 1)) ≤
      ((Finset.range m).filter (fun i => IsCornerCut P hP (p i - 1) ∧
        IsCornerCut P hP (p (i + 1) - 1))).card + 1 := by
  classical
  set k := (kids P).length with hk
  have adjc : ∀ {a b : Fin (n + 1)}, (dissectionGraph D).Adj a b →
      (dissectionGraph D).Adj (cutVertex (a - 1)) (cutVertex (b - 1)) := by
    intro a b h
    rwa [cutVertex_sub_one, cutVertex_sub_one]
  have hlo : (lo P).val = cN P hP 0 := (cN_zero P hP).symm
  have hhi : (hi P).val = cN P hP k := (cN_last P hP).symm
  refine face_estimate (G := dissectionGraph D) p m hadj hgeo (k + 1)
    (fun v => IsCornerCut P hP (v - 1)) (fun v => cornerIdx P hP (v - 1))
    (fun v => posC (hn := hn) P (v - 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · -- hι
    rintro c ⟨i, hi, hc⟩
    rw [cornerIdx_eq P hP hi hc]
    omega
  · -- H1
    intro a a' h ha ha'
    have h' := adjc h
    rcases region P hP _ ha with hout | ⟨j, hj, h1, h2⟩
    · rw [posC_outer P _ (by omega)]
      rcases region P hP _ ha' with hout' | ⟨j', hj', h1', h2'⟩
      · rw [posC_outer P _ (by omega)]
      · exfalso
        have hin := kid_inner P hP hj' h1' h2'
        have hs := sep P h'.symm (Fin.lt_def.mpr hin.1) (Fin.lt_def.mpr hin.2)
        have := Fin.le_def.mp hs.1
        have := Fin.le_def.mp hs.2
        omega
    · rw [posC_kid P hP _ j hj h1.le h2]
      rcases region P hP _ ha' with hout' | ⟨j', hj', h1', h2'⟩
      · exfalso
        have hin := kid_inner P hP hj h1 h2
        have hs := sep P h' (Fin.lt_def.mpr hin.1) (Fin.lt_def.mpr hin.2)
        have := Fin.le_def.mp hs.1
        have := Fin.le_def.mp hs.2
        omega
      · rw [posC_kid P hP _ j' hj' h1'.le h2']
        have hkj := cN_kid P hP j hj
        have hs := sep (kids P)[j] h' (Fin.lt_def.mpr (by rw [hkj.1]; exact h1))
          (Fin.lt_def.mpr (by rw [hkj.2]; exact h2))
        have hs1 := Fin.le_def.mp hs.1
        have hs2 := Fin.le_def.mp hs.2
        rw [hkj.1] at hs1
        rw [hkj.2] at hs2
        have hc1 : cN P hP j ≠ (a' - 1).val := fun h => ha' ⟨j, hj.le, h⟩
        have hc2 : cN P hP (j + 1) ≠ (a' - 1).val := fun h => ha' ⟨j + 1, hj, h⟩
        rw [kid_unique P hP hj hj' (by omega) (by omega) h1'.le h2']
  · -- H2
    rintro a c h ha ⟨i, hi, hc⟩
    have h' := adjc h
    rw [cornerIdx_eq P hP hi hc]
    have hn' := corner_nbr P hP ⟨i, hi, hc⟩ h'
    rcases region P hP _ ha with hout | ⟨j, hj, h1, h2⟩
    · rw [posC_outer P _ (by omega)]
      rcases hn'.1 hout with h0 | h0
      · left; exact (cN_inj P hP hi (Nat.zero_le _) (hc.trans h0)).symm
      · right
        rw [cN_inj P hP hi le_rfl (hc.trans h0), Nat.mod_self]
    · rw [posC_kid P hP _ j hj h1.le h2]
      rcases hn'.2 j hj h1 h2 with h0 | h0
      · right
        rw [cN_inj P hP hi hj.le (hc.trans h0), Nat.mod_eq_of_lt (by omega)]
      · left; exact (cN_inj P hP hi hj (hc.trans h0)).symm
  · -- H3
    rintro a a' c c' ha ha' hpos hac ha'c' ⟨i, hik, hc⟩ ⟨i', hik', hc'⟩ hne
    have hn1 := corner_nbr P hP ⟨i, hik, hc⟩ (adjc hac)
    have hn2 := corner_nbr P hP ⟨i', hik', hc'⟩ (adjc ha'c')
    have hyy : (c - 1).val ≠ (c' - 1).val := by
      intro h
      apply hne
      rw [← cutVertex_sub_one c, ← cutVertex_sub_one c', Fin.ext h]
    -- adjacency of two corners given by the endpoints of a span
    have key : ∀ Q : Span D, ((c - 1).val = (lo Q).val ∨ (c - 1).val = (hi Q).val) →
        ((c' - 1).val = (lo Q).val ∨ (c' - 1).val = (hi Q).val) →
        (dissectionGraph D).Adj c c' := by
      intro Q h1 h2
      rw [← cutVertex_sub_one c, ← cutVertex_sub_one c']
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hyy (h1.trans h2.symm)).elim
      · rw [Fin.ext h1, Fin.ext h2]; exact span_adj Q
      · rw [Fin.ext h1, Fin.ext h2]; exact (span_adj Q).symm
      · exact (hyy (h1.trans h2.symm)).elim
    rcases region P hP _ ha with hout | ⟨j, hj, h1, h2⟩ <;>
      rcases region P hP _ ha' with hout' | ⟨j', hj', h1', h2'⟩
    · apply key P
      · rw [hlo, hhi]; exact hn1.1 hout
      · rw [hlo, hhi]; exact hn2.1 hout'
    · rw [posC_outer P (a - 1) (by omega), posC_kid P hP (a' - 1) j' hj' h1'.le h2'] at hpos
      omega
    · rw [posC_outer P (a' - 1) (by omega), posC_kid P hP (a - 1) j hj h1.le h2] at hpos
      omega
    · rw [posC_kid P hP _ j hj h1.le h2, posC_kid P hP _ j' hj' h1'.le h2'] at hpos
      have hjj : j = j' := by omega
      subst hjj
      have hkj := cN_kid P hP j hj
      apply key (kids P)[j]
      · rw [hkj.1, hkj.2]; exact hn1.2 j hj h1 h2
      · rw [hkj.1, hkj.2]; exact hn2.2 j hj h1' h2'
  · -- H4
    rintro c c' ⟨i, hi, hc⟩ ⟨i', hi', hc'⟩ h
    rw [cornerIdx_eq P hP hi hc, cornerIdx_eq P hP hi' hc']
    obtain ⟨Q, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩ := adj_cut_iff.mp (adjc h)
    · rcases corner_span P hP Q hi hi' (by rw [hq1]; exact hc.symm) (by rw [hq2]; exact hc'.symm)
        with ⟨h0, h1, _⟩ | ⟨h0, _⟩
      · subst h0 h1; simp only [cycleDist, Nat.dist]; omega
      · subst h0; simp only [cycleDist, Nat.dist]; omega
    · rcases corner_span P hP Q hi' hi (by rw [hq1]; exact hc'.symm) (by rw [hq2]; exact hc.symm)
        with ⟨h0, h1, _⟩ | ⟨h0, _⟩
      · subst h0 h1; simp only [cycleDist, Nat.dist]; omega
      · subst h0; simp only [cycleDist, Nat.dist]; omega
  · -- H5
    rintro c ⟨i, hi, hc⟩
    rw [cornerIdx_eq P hP hi hc]
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [posC_outer P _ (Or.inr (by rw [hhi, hk, ← h, hc])), h, Nat.mod_self]
    · rw [posC_kid P hP _ i h (by rw [hc]) (by rw [← hc]; exact cN_lt P hP (by omega) h),
        Nat.mod_eq_of_lt (by omega)]

end Face

end Looptrees.Proofs.Corollary1_3
