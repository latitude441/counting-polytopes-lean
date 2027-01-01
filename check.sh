#!/usr/bin/env bash
# check.sh: the checks of VERIFY.md. It stops at the first failure.
#   bash check.sh            all four steps
#   bash check.sh files      file hashes and the form of the files; needs no Lean
#   bash check.sh build      lake build
#   bash check.sh axioms     the axioms of 95 theorems and definitions, among them all that the table of README.md names
#   bash check.sh compare    lake comparator: Challenge.lean against Solution.lean
# The script cannot show that a statement says what the paper says. Read Challenge.lean for that.
# Needs: Linux, bash, git, elan, and for `compare` also bwrap (package bubblewrap). Run `lake exe cache get` before the first build.
# LEAN_NUM_THREADS=4 in front of the command limits the number of threads and so the memory. The logs are in .lake/.
set -euo pipefail
cd "$(dirname "$0")"
fail() { echo "FAIL: $*"; exit 1; }

files() {
  echo "step files: hashes of VERIFY.md, form of the files"
  local n=0 want path have f names k
  # One line of VERIFY.md is `sha256  file` or `sha256  folder/`. The hash of a folder is the sha256 of the sorted list of the hashes of its files.
  while read -r want path; do
    case $path in
      */) [ -d "$path" ] || fail "$path is missing"
          have=$(find "${path%/}" -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum) ;;
      *)  [ -f "$path" ] || fail "$path is missing"; have=$(sha256sum < "$path") ;;
    esac
    [ "${have%% *}" = "$want" ] || fail "the hash of $path is not the one in VERIFY.md"
    n=$((n + 1))
  done < <(grep -E '^[0-9a-f]{64}  ' VERIFY.md)
  [ "$n" -gt 0 ] || fail "VERIFY.md has no hashes"
  for f in $(ls -A); do
    case $f in .git|.lake|VERIFY.md) continue ;; esac
    [ ! -d "$f" ] || f=$f/
    grep -qE "^[0-9a-f]{64}  $f\$" VERIFY.md || fail "$f is not in the list of VERIFY.md"
  done
  echo "  $n hashes agree"
  n=0
  while IFS= read -r -d '' f; do
    n=$((n + 1))
    [ "$(wc -l < "$f")" -le 10000 ] || fail "$f has more than 10000 lines"
    grep -qx 'module' "$f" || fail "$f is not a module"
    [ "$f" = ./Challenge.lean ] || ! grep -qE '(^|[[:space:]])sorry[[:space:]]*$' "$f" || fail "sorry in $f"
  done < <(find . -path ./.lake -prune -o -name '*.lean' -print0)
  echo "  $n Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean"
  names=$(sed -n '/"theorem_names"/,/]/p' comparator.json | grep -oE '"[^"]+"' | tr -d '"' | grep -vx theorem_names)
  for k in $names; do grep -qE "^theorem ${k##*.}( |\$)" Challenge.lean || fail "$k is not in Challenge.lean"; done
  k=$(printf '%s\n' "$names" | wc -l)
  [ "$(grep -cE '(^ *|:= )sorry$' Challenge.lean)" -eq "$k" ] || fail "Challenge.lean has a sorry that comparator.json does not name"
  [ "$(sed -n '/"permitted_axioms"/,/]/p' comparator.json | grep -oE '"[^"]+"' | tr -d '"' | grep -vx permitted_axioms | LC_ALL=C sort | tr '\n' ' ')" = "Classical.choice Quot.sound propext " ] ||
    fail "comparator.json permits other axioms"
  echo "  comparator.json: $k theorems, three permitted axioms"
}

mathlib() { [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] || fail "there is no compiled Mathlib; run: lake exe cache get"; }

build() {
  echo "step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)"
  mathlib
  { lake build && lake build Challenge Solution; } > .lake/check-build.log 2>&1 || { grep -E '^error|✖' .lake/check-build.log | head -20; fail "build"; }
  ! grep -E 'declaration uses .sorry' .lake/check-build.log | grep -vE '(^|[ /])Challenge\.lean:' || fail "a proof uses sorry"
  grep 'Build completed' .lake/check-build.log | sed 's/^/  /'
}

axioms_of() { # axioms_of FILE "MODULES" "NAMES"
  local out bad n
  { printf 'import %s\n' $2; printf '#print axioms %s\n' $3; } > ".lake/$1.lean"
  lake env lean ".lake/$1.lean" > ".lake/$1.log" 2>&1 || { grep -i error ".lake/$1.log" | head; fail "Lean could not print the axioms (.lake/$1.log)"; }
  out=$(tr '\n' ' ' < ".lake/$1.log" | sed "s/'[^' ]*' d/\n&/g")
  n=$(printf '%s\n' "$out" | grep -cE "depends on axioms: \[|does not depend on any axioms" || true)
  [ "$n" -eq "$(printf '%s\n' $3 | wc -l)" ] || fail "$n names have an axiom line, not $(printf '%s\n' $3 | wc -l) (.lake/$1.log)"
  bad=$(printf '%s\n' "$out" | sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' | tr ',' '\n' | tr -d ' ' | grep . | grep -vxE 'propext|Classical\.choice|Quot\.sound' | sort -u || true)
  [ -z "$bad" ] || fail "other axioms: $bad"
  echo "  $n names, only the axioms propext, Classical.choice, Quot.sound"
}

axioms() {
  echo "step axioms"
  mathlib
  axioms_of check-axioms-1 "
    Solution CountingPolytopes.Statements CountingPolytopes.AdmissibleCaps CountingPolytopes.Remarks.LabelledTypes
    CountingPolytopes.Remarks.SecondOrder CountingPolytopes.Remarks.SimplicialTypes CountingPolytopes.Remarks.DirectSum
    CountingPolytopes.Remarks.SumPrinted CountingPolytopes.Remarks.TableBounds CountingPolytopes.Remarks.TypeBounds
    CountingPolytopes.Remarks.Display12 CountingPolytopes.ShortPaper.NewVertex CountingPolytopes.ShortPaper.NewVertexSum
    CountingPolytopes.ShortPaper.NewVertexCount CountingPolytopes.ShortPaper.TwelveGons CountingPolytopes.ShortPaper.TwelveCount
    CountingPolytopes.ShortPaper.PentagonRecursion CountingPolytopes.ShortPaper.ConstructionLimit" "
    PolytopeCounts.theorem_1_1 PolytopeCounts.theorem_1_1_precise PolytopeCounts.theorem_1_2 PolytopeCounts.theorem_7_3
    CountingPolytopes.Simplicial.count_simplicial CountingPolytopes.Simplicial.count_simplicial_eps CountingPolytopes.thm_count
    CountingPolytopes.lem_box4 CountingPolytopes.lem_box5 CountingPolytopes.lem_rays_even CountingPolytopes.lem_rays_odd CountingPolytopes.lem_holes
    CountingPolytopes.GeneralCaps.Admissible Short.Adm.AdmPE Short.Adm.AdmPO PT4.Dim.AdmE PT4.Dim.AdmO CountingPolytopes.lem_cross_even
    CountingPolytopes.lem_cross_odd CountingPolytopes.lem_kernel_even CountingPolytopes.lem_kernel_odd CountingPolytopes.prop_vertices_even
    CountingPolytopes.prop_vertices_odd CountingPolytopes.prop_vertices_number CountingPolytopes.thm_rigid_even CountingPolytopes.thm_rigid_odd
    CountingPolytopes.lem_dim4_even CountingPolytopes.lem_dim4_odd CountingPolytopes.lem_five CountingPolytopes.lem_level
    CountingPolytopes.lem_standard CountingPolytopes.lem_glue_even CountingPolytopes.lem_glue_odd CountingPolytopes.lem_glue_maps_even
    CountingPolytopes.lem_glue_maps_odd CountingPolytopes.lem_link CountingPolytopes.lem_families_even CountingPolytopes.lem_families_odd
    CountingPolytopes.SecondOrder.count_second_order CountingPolytopes.Labelled.labelled_of_type CountingPolytopes.Labelled.labelled_lower
    CountingPolytopes.Labelled.types_upper CountingPolytopes.Labelled.card_aut_le CountingPolytopes.Labelled.alon_bound
    CountingPolytopes.DirectSum.direct_sum CountingPolytopes.SumPrinted.facet_even CountingPolytopes.ShortPaper.NewVertex.facets_sum
    CountingPolytopes.ShortPaper.TwelveGons.ι_mk CountingPolytopes.ShortPaper.TwelveGons.ι_inj CountingPolytopes.ShortPaper.TwelveGons.a_eq
    CountingPolytopes.ShortPaper.TwelveGons.T_w CountingPolytopes.ShortPaper.TwelveGons.T_t2 CountingPolytopes.ShortPaper.TwelveGons.neg_of
    CountingPolytopes.ShortPaper.TwelveGons.tri CountingPolytopes.ShortPaper.TwelveGons.neg_iff CountingPolytopes.ShortPaper.TwelveGons.zero_iff
    CountingPolytopes.ShortPaper.TwelveGons.pos_iff CountingPolytopes.ShortPaper.TwelveGons.nz_eq
    CountingPolytopes.ShortPaper.TwelveGons.determines_iff CountingPolytopes.ShortPaper.TwelveGons.example_twelve
    CountingPolytopes.ShortPaper.NewVertex.vertex_of_facet CountingPolytopes.ShortPaper.NewVertex.mem_Zc
    CountingPolytopes.ShortPaper.NewVertex.none_Zc CountingPolytopes.ShortPaper.NewVertex.tz CountingPolytopes.ShortPaper.NewVertex.small
    CountingPolytopes.ShortPaper.NewVertex.Zc_inj CountingPolytopes.ShortPaper.NewVertex.common CountingPolytopes.ShortPaper.NewVertex.side_inj
    CountingPolytopes.ShortPaper.NewVertex.Zc_card CountingPolytopes.ShortPaper.NewVertex.Zs_card CountingPolytopes.ShortPaper.NewVertex.facets_count
    CountingPolytopes.ShortPaper.TwelveGons.h0 CountingPolytopes.ShortPaper.TwelveGons.th12 CountingPolytopes.ShortPaper.TwelveGons.lift_old
    CountingPolytopes.ShortPaper.TwelveGons.lift_pts CountingPolytopes.ShortPaper.TwelveGons.TT_lift CountingPolytopes.ShortPaper.TwelveGons.adj_nbc
    CountingPolytopes.ShortPaper.TwelveGons.count_pos CountingPolytopes.ShortPaper.TwelveGons.count_neg
    CountingPolytopes.ShortPaper.TwelveGons.count_sides CountingPolytopes.ShortPaper.TwelveGons.old_cell
    CountingPolytopes.ShortPaper.TwelveGons.one_side CountingPolytopes.ShortPaper.TwelveGons.example_count
    CountingPolytopes.ShortPaper.TwelveGons.same_region CountingPolytopes.ShortPaper.NewVertex.new_facets
    CountingPolytopes.ShortPaper.ConstructionLimit.prod_le CountingPolytopes.ShortPaper.ConstructionLimit.absorb
    CountingPolytopes.ShortPaper.ConstructionLimit.open_count CountingPolytopes.ShortPaper.PentagonRecursion.golden
    CountingPolytopes.ShortPaper.PentagonRecursion.cos_72 CountingPolytopes.ShortPaper.PentagonRecursion.cos_144
    CountingPolytopes.ShortPaper.PentagonRecursion.pentagon CountingPolytopes.ShortPaper.PentagonRecursion.star_polygon
    CountingPolytopes.TypeBounds.display_1_2_printed CountingPolytopes.TableBounds.table_1_1_bounds"
}

compare() {
  echo "step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)"
  mathlib
  lake comparator --config comparator.json > .lake/check-compare.log 2>&1 || { grep -E '^error|✖' .lake/check-compare.log | head -20; fail "compare"; }
  grep -q '^Your solution is okay!' .lake/check-compare.log || fail "compare: no verdict in the log"
  grep -E 'accepts the solution|^Your solution is okay!' .lake/check-compare.log | sed 's/^/  /'
}

case ${1:-all} in
  all) files; build; axioms; compare ;;
  files|build|axioms|compare) "$1" ;;
  *) sed -n '2,/^set /p' "$0" | grep '^#'; exit 2 ;;
esac
echo "CHECK PASS: ${1:-all}"
