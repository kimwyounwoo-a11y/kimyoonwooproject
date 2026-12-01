
#!/usr/bin/env python3
"""
스도쿠 탐색 알고리즘 성능 벤치마킹
고급 알고리즘 중간 보고서 (학번 2026193013 김윤우)

구현 알고리즘
  1) Backtracking : 기본 DFS (행 우선 순서로 첫 빈칸부터, 휴리스틱 없음)
  2) CSP          : MRV 휴리스틱 + Forward Checking
  3) DLX          : Knuth's Algorithm X + Dancing Links (Exact Cover)

측정 지표
  - 실행 시간(ms)  : time.perf_counter, 퍼즐 입력 ~ 정답 도출 (DLX 행렬 구축 시간 포함)
  - 탐색 노드 수   : 핵심 재귀 탐색 함수 호출 횟수

사용 예
  python sudoku_benchmark.py                       # 난이도별 100개, 5회 반복 (보고서 계획 그대로)
  python sudoku_benchmark.py --num 20 --repeat 3   # 빠른 테스트
  python sudoku_benchmark.py --puzzle-file my.csv  # 직접 가진 퍼즐 사용 (difficulty,puzzle 형식)
"""
import argparse
import csv
import os
import random
import statistics
import sys
import time

# ============================================================
# 공통
# ============================================================
class SearchTimeout(Exception):
    pass


class Counter:
    """탐색 노드 수 + 시간 제한 관리"""

    def __init__(self, timeout=None):
        self.nodes = 0
        self.deadline = None if timeout is None else time.perf_counter() + timeout

    def tick(self):
        self.nodes += 1
        # perf_counter 호출 비용을 줄이기 위해 1024회마다 확인
        if self.deadline is not None and (self.nodes & 1023) == 0:
            if time.perf_counter() > self.deadline:
                raise SearchTimeout()


def parse(s):
    s = s.strip().replace(".", "0")
    assert len(s) == 81, "퍼즐은 81자여야 합니다"
    return [int(ch) for ch in s]


def is_valid_solution(sol, puzzle):
    if sol is None:
        return False
    if any(p and p != s for p, s in zip(puzzle, sol)):
        return False
    full = set(range(1, 10))
    for i in range(9):
        if set(sol[i * 9:i * 9 + 9]) != full:
            return False
        if set(sol[i::9]) != full:
            return False
    for br in range(0, 9, 3):
        for bc in range(0, 9, 3):
            if {sol[(br + r) * 9 + bc + c] for r in range(3) for c in range(3)} != full:
                return False
    return True


# ============================================================
# 1) Backtracking (기본 DFS)
# ============================================================
def solve_backtracking(puzzle, timeout=None, ctr=None):
    """행 우선으로 첫 빈칸을 찾아 1~9를 순서대로 대입, 위반 시 되돌아감."""
    ctr = ctr or Counter(timeout)
    g = list(puzzle)
    empties = [i for i in range(81) if g[i] == 0]

    def ok(pos, v):
        r, c = divmod(pos, 9)
        for k in range(9):
            if g[r * 9 + k] == v or g[k * 9 + c] == v:
                return False
        br, bc = r - r % 3, c - c % 3
        for rr in range(br, br + 3):
            for cc in range(bc, bc + 3):
                if g[rr * 9 + cc] == v:
                    return False
        return True

    def dfs(idx):
        ctr.tick()
        if idx == len(empties):
            return True
        pos = empties[idx]
        for v in range(1, 10):
            if ok(pos, v):
                g[pos] = v
                if dfs(idx + 1):
                    return True
                g[pos] = 0  # 상태 복구
        return False

    sys.setrecursionlimit(10000)
    return (g if dfs(0) else None), ctr.nodes


# ============================================================
# 2) CSP : MRV + Forward Checking
# ============================================================
_PEERS = []
for _p in range(81):
    _r, _c = divmod(_p, 9)
    _s = set()
    for _k in range(9):
        _s.add(_r * 9 + _k)
        _s.add(_k * 9 + _c)
    _br, _bc = _r - _r % 3, _c - _c % 3
    for _rr in range(_br, _br + 3):
        for _cc in range(_bc, _bc + 3):
            _s.add(_rr * 9 + _cc)
    _s.discard(_p)
    _PEERS.append(tuple(sorted(_s)))

_POPCNT = [bin(i).count("1") for i in range(512)]


def solve_csp(puzzle, timeout=None, ctr=None):
    """도메인을 비트마스크(bit v-1 = 값 v 가능)로 관리.
    - MRV : 도메인 크기가 가장 작은 빈칸 선택
    - Forward Checking : 값 확정 시 이웃(peer)의 도메인에서 즉시 제거, 공집합이면 가지치기
    """
    ctr = ctr or Counter(timeout)
    dom = [0x1FF] * 81
    g = [0] * 81

    # 초기 단서 반영 (전파)
    def assign(pos, v, trail):
        bit = 1 << (v - 1)
        g[pos] = v
        for q in _PEERS[pos]:
            if g[q] == 0 and dom[q] & bit:
                trail.append((q, dom[q]))
                dom[q] &= ~bit
                if dom[q] == 0:
                    return False
            elif g[q] == v:
                return False
        return True

    init_trail = []
    for i, v in enumerate(puzzle):
        if v:
            if not assign(i, v, init_trail):
                return None, ctr.nodes
    # 단서 칸의 도메인은 의미 없으므로 g[]로 구분

    def dfs():
        ctr.tick()
        # MRV: 빈칸 중 후보가 가장 적은 칸
        best, best_n = -1, 10
        for p in range(81):
            if g[p] == 0:
                n = _POPCNT[dom[p]]
                if n < best_n:
                    best, best_n = p, n
                    if n <= 1:
                        break
        if best == -1:
            return True
        if best_n == 0:
            return False
        d = dom[best]
        for v in range(1, 10):
            if d & (1 << (v - 1)):
                trail = []
                if assign(best, v, trail) and dfs():
                    return True
                # 상태 복구
                for q, old in reversed(trail):
                    dom[q] = old
                g[best] = 0
        return False

    sys.setrecursionlimit(10000)
    return (g[:] if dfs() else None), ctr.nodes


# ============================================================
# 3) Knuth's Algorithm X + Dancing Links
# ============================================================
class DLX:
    """스도쿠 → Exact Cover (324 제약 × 최대 729 후보행)
    제약: 칸(81) + 행-숫자(81) + 열-숫자(81) + 박스-숫자(81)
    """

    def __init__(self, puzzle):
        n_cols = 324
        self.L = list(range(-1, n_cols))
        self.R = list(range(1, n_cols + 2))
        self.L[0] = n_cols
        self.R[n_cols] = 0
        self.U = list(range(n_cols + 1))
        self.D = list(range(n_cols + 1))
        self.C = list(range(n_cols + 1))
        self.S = [0] * (n_cols + 1)
        self.info = {}  # 노드 -> (r, c, d)

        for pos in range(81):
            r, c = divmod(pos, 9)
            b = (r // 3) * 3 + c // 3
            vals = [puzzle[pos]] if puzzle[pos] else range(1, 10)
            for d in vals:
                d0 = d - 1
                cols = (1 + pos, 1 + 81 + r * 9 + d0,
                        1 + 162 + c * 9 + d0, 1 + 243 + b * 9 + d0)
                self._add_row(cols, (r, c, d))

    def _add_row(self, cols, tag):
        L, R, U, D, C, S = self.L, self.R, self.U, self.D, self.C, self.S
        first = None
        for col in cols:
            n = len(L)
            L.append(n); R.append(n)
            u = U[col]
            U.append(u); D.append(col)
            D[u] = n; U[col] = n
            C.append(col)
            S[col] += 1
            self.info[n] = tag
            if first is None:
                first = n
            else:
                last = L[first]
                L[n] = last; R[n] = first
                R[last] = n; L[first] = n

    def _cover(self, c):
        L, R, U, D, C, S = self.L, self.R, self.U, self.D, self.C, self.S
        L[R[c]] = L[c]; R[L[c]] = R[c]
        i = D[c]
        while i != c:
            j = R[i]
            while j != i:
                U[D[j]] = U[j]; D[U[j]] = D[j]
                S[C[j]] -= 1
                j = R[j]
            i = D[i]

    def _uncover(self, c):
        L, R, U, D, C, S = self.L, self.R, self.U, self.D, self.C, self.S
        i = U[c]
        while i != c:
            j = L[i]
            while j != i:
                S[C[j]] += 1
                U[D[j]] = j; D[U[j]] = j
                j = L[j]
            i = U[i]
        L[R[c]] = c; R[L[c]] = c

    def solve(self, ctr, limit=1):
        """해를 최대 limit개까지 탐색. (해 목록, ) 반환"""
        L, R, D, C, S = self.L, self.R, self.D, self.C, self.S
        sols = []
        path = []

        def search():
            ctr.tick()
            if R[0] == 0:
                sols.append(list(path))
                return len(sols) >= limit
            # 가장 작은 열 선택 (S heuristic)
            c = R[0]; best = c; m = S[c]
            while c != 0:
                if S[c] < m:
                    best, m = c, S[c]
                    if m <= 1:
                        break
                c = R[c]
            if m == 0:
                return False
            c = best
            self._cover(c)
            r = D[c]
            while r != c:
                path.append(r)
                j = R[r]
                while j != r:
                    self._cover(C[j]); j = R[j]
                if search():
                    return True
                j = L[r]
                while j != r:
                    self._uncover(C[j]); j = L[j]
                path.pop()
                r = D[r]
            self._uncover(c)
            return False

        sys.setrecursionlimit(10000)
        search()
        return sols


def solve_dlx(puzzle, timeout=None, ctr=None):
    ctr = ctr or Counter(timeout)
    dlx = DLX(puzzle)  # 행렬 구축 비용 포함
    sols = dlx.solve(ctr, limit=1)
    if not sols:
        return None, ctr.nodes
    g = list(puzzle)
    for node in sols[0]:
        r, c, d = dlx.info[node]
        g[r * 9 + c] = d
    return g, ctr.nodes


def count_solutions(puzzle, limit=2):
    """유일해 검사용 (DLX 사용)"""
    ctr = Counter(None)
    return len(DLX(puzzle).solve(ctr, limit=limit))


ALGORITHMS = {
    "Backtracking": solve_backtracking,
    "CSP(MRV+FC)": solve_csp,
    "DLX": solve_dlx,
}

# ============================================================
# 퍼즐 생성 (유일해 보장) / 로드
# ============================================================
DIFFICULTY_CLUES = {"Easy": 40, "Hard": 30, "Evil": 24}  # 목표 단서(숫자) 개수


def random_full_grid(rng):
    base = lambda r, c: (3 * (r % 3) + r // 3 + c) % 9
    def shuffled(n=3):
        groups = list(range(n)); rng.shuffle(groups)
        return [g * n + x for g in groups for x in rng.sample(range(n), n)]
    rows, cols = shuffled(), shuffled()
    digits = list(range(1, 10)); rng.shuffle(digits)
    return [digits[base(r, c)] for r in rows for c in cols]


def make_puzzle(rng, clues):
    grid = random_full_grid(rng)
    puz = grid[:]
    order = list(range(81)); rng.shuffle(order)
    n_clues = 81
    for pos in order:
        if n_clues <= clues:
            break
        keep = puz[pos]
        puz[pos] = 0
        if count_solutions(puz, 2) != 1:
            puz[pos] = keep  # 유일해가 깨지면 복구
        else:
            n_clues -= 1
    return "".join(map(str, puz))


def generate_puzzles(num, seed):
    rng = random.Random(seed)
    data = []
    for diff, clues in DIFFICULTY_CLUES.items():
        for i in range(num):
            data.append((diff, make_puzzle(rng, clues)))
            print(f"\r퍼즐 생성 중: {diff} {i + 1}/{num}", end="", flush=True)
        print()
    return data


def load_or_make(path, num, seed):
    if path and os.path.exists(path):
        with open(path, newline="", encoding="utf-8") as f:
            rows = [(r["difficulty"], r["puzzle"]) for r in csv.DictReader(f)]
        print(f"퍼즐 {len(rows)}개를 {path} 에서 불러왔습니다.")
        return rows
    data = generate_puzzles(num, seed)
    if path:
        with open(path, "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f); w.writerow(["difficulty", "puzzle"]); w.writerows(data)
        print(f"퍼즐을 {path} 에 저장했습니다. (다음 실행부터 재사용)")
    return data


# ============================================================
# 벤치마크
# ============================================================
def run_benchmark(puzzles, repeat, timeout):
    results = []  # dict 리스트
    total = len(puzzles) * len(ALGORITHMS)
    done = 0
    for idx, (diff, ps) in enumerate(puzzles):
        puzzle = parse(ps)
        for name, fn in ALGORITHMS.items():
            times, nodes, status = [], 0, "ok"
            for rep in range(repeat):
                ctr = Counter(timeout)
                t0 = time.perf_counter()
                try:
                    sol, nodes = fn(puzzle, ctr=ctr)
                    elapsed = (time.perf_counter() - t0) * 1000
                    if not is_valid_solution(sol, puzzle):
                        status = "invalid"
                    times.append(elapsed)
                except SearchTimeout:
                    status = "timeout"
                    nodes = ctr.nodes
                    times.append(timeout * 1000)
                    break  # 시간초과면 반복하지 않음
            results.append({
                "difficulty": diff, "puzzle_id": idx, "algorithm": name,
                "time_ms": statistics.mean(times), "nodes": nodes, "status": status,
            })
            done += 1
        print(f"\r벤치마크 진행: {done}/{total}", end="", flush=True)
    print()
    return results


def summarize(results):
    diffs = list(DIFFICULTY_CLUES)
    algos = list(ALGORITHMS)
    summary = []
    for d in diffs:
        for a in algos:
            rs = [r for r in results if r["difficulty"] == d and r["algorithm"] == a]
            if not rs:
                continue
            ts = [r["time_ms"] for r in rs]
            ns = [r["nodes"] for r in rs]
            summary.append({
                "difficulty": d, "algorithm": a, "count": len(rs),
                "mean_time_ms": statistics.mean(ts),
                "median_time_ms": statistics.median(ts),
                "max_time_ms": max(ts),
                "mean_nodes": statistics.mean(ns),
                "median_nodes": statistics.median(ns),
                "max_nodes": max(ns),
                "timeouts": sum(r["status"] == "timeout" for r in rs),
                "invalid": sum(r["status"] == "invalid" for r in rs),
            })
    return summary


def print_table(summary):
    hdr = ["난이도", "알고리즘", "평균시간(ms)", "중앙값(ms)", "최대(ms)",
           "평균노드", "중앙값노드", "최대노드", "시간초과"]
    rows = [[s["difficulty"], s["algorithm"], f'{s["mean_time_ms"]:.3f}',
             f'{s["median_time_ms"]:.3f}', f'{s["max_time_ms"]:.1f}',
             f'{s["mean_nodes"]:,.1f}', f'{s["median_nodes"]:,.0f}',
             f'{s["max_nodes"]:,}', f'{s["timeouts"]}/{s["count"]}'] for s in summary]
    widths = [max(len(str(x)) for x in col) + 2 for col in zip(hdr, *rows)]
    def line(cells):
        return "".join(str(c).rjust(w) for c, w in zip(cells, widths))
    print("\n" + line(hdr))
    print("-" * sum(widths))
    for r in rows:
        print(line(r))
    if any(s["timeouts"] for s in summary):
        print("\n※ 시간초과 퍼즐은 제한 시간 값으로 계산되었고 노드 수는 중단 시점까지의 값입니다 (실제보다 낮게 측정됨).")


def save_csvs(results, summary, outdir):
    os.makedirs(outdir, exist_ok=True)
    p1 = os.path.join(outdir, "raw_results.csv")
    p2 = os.path.join(outdir, "summary_table.csv")
    with open(p1, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.DictWriter(f, fieldnames=list(results[0])); w.writeheader(); w.writerows(results)
    with open(p2, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.DictWriter(f, fieldnames=list(summary[0])); w.writeheader(); w.writerows(summary)
    print(f"표 저장: {p1}, {p2}")


def plot_results(results, summary, outdir):
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        from matplotlib import font_manager
    except ImportError:
        print("matplotlib 이 없어 그래프를 건너뜁니다. (pip install matplotlib)")
        return

    # 한글 폰트 자동 선택
    for fname in ["Malgun Gothic", "AppleGothic", "NanumGothic", "Noto Sans CJK KR",
                  "Noto Sans CJK SC", "Noto Sans CJK JP"]:
        if any(fname == f.name for f in font_manager.fontManager.ttflist):
            plt.rcParams["font.family"] = fname
            break
    plt.rcParams["axes.unicode_minus"] = False

    diffs = [d for d in DIFFICULTY_CLUES if any(s["difficulty"] == d for s in summary)]
    algos = list(ALGORITHMS)
    colors = {"Backtracking": "#ef4444", "CSP(MRV+FC)": "#3b82f6", "DLX": "#10b981"}
    width = 0.26

    def grouped_bar(ax, key, title, ylabel):
        for i, a in enumerate(algos):
            vals = [next(s[key] for s in summary if s["difficulty"] == d and s["algorithm"] == a)
                    for d in diffs]
            xs = [j + (i - 1) * width for j in range(len(diffs))]
            bars = ax.bar(xs, vals, width, label=a, color=colors[a])
            for x, v in zip(xs, vals):
                ax.text(x, v, f"{v:,.3g}", ha="center", va="bottom", fontsize=7)
        ax.set_xticks(range(len(diffs)))
        ax.set_xticklabels(diffs)
        ax.set_yscale("log")
        ax.set_title(title)
        ax.set_ylabel(ylabel)
        ax.grid(axis="y", alpha=0.3)
        ax.legend()

    # 그림 1: 평균 실행시간 / 평균 탐색 노드 수
    fig, axes = plt.subplots(1, 2, figsize=(13, 5))
    grouped_bar(axes[0], "mean_time_ms", "난이도별 평균 실행 시간", "ms (log scale)")
    grouped_bar(axes[1], "mean_nodes", "난이도별 평균 탐색 노드 수", "노드 수 (log scale)")
    fig.tight_layout()
    p = os.path.join(outdir, "comparison_mean.png")
    fig.savefig(p, dpi=150); plt.close(fig)
    print(f"그래프 저장: {p}")

    # 그림 2: 분포(박스플롯)
    fig, axes = plt.subplots(2, len(diffs), figsize=(5 * len(diffs), 8), squeeze=False)
    for col, d in enumerate(diffs):
        for row, (key, lab) in enumerate([("time_ms", "실행 시간 (ms)"), ("nodes", "탐색 노드 수")]):
            data = [[max(r[key], 1e-3) for r in results
                     if r["difficulty"] == d and r["algorithm"] == a] for a in algos]
            ax = axes[row][col]
            bp = ax.boxplot(data, patch_artist=True)
            ax.set_xticklabels(algos, fontsize=8)
            for patch, a in zip(bp["boxes"], algos):
                patch.set_facecolor(colors[a]); patch.set_alpha(0.6)
            ax.set_yscale("log")
            ax.set_title(f"{d} - {lab}")
            ax.grid(axis="y", alpha=0.3)
    fig.tight_layout()
    p = os.path.join(outdir, "comparison_distribution.png")
    fig.savefig(p, dpi=150); plt.close(fig)
    print(f"그래프 저장: {p}")

    # 그림 3: 퍼즐별 산점도 (노드 수 vs 시간)
    fig, ax = plt.subplots(figsize=(7, 5))
    for a in algos:
        rs = [r for r in results if r["algorithm"] == a]
        ax.scatter([max(r["nodes"], 1) for r in rs], [max(r["time_ms"], 1e-3) for r in rs],
                   s=12, alpha=0.5, label=a, color=colors[a])
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.set_xlabel("탐색 노드 수"); ax.set_ylabel("실행 시간 (ms)")
    ax.set_title("퍼즐별 노드 수 vs 실행 시간")
    ax.grid(alpha=0.3); ax.legend()
    fig.tight_layout()
    p = os.path.join(outdir, "comparison_scatter.png")
    fig.savefig(p, dpi=150); plt.close(fig)
    print(f"그래프 저장: {p}")


# ============================================================
def main():
    ap = argparse.ArgumentParser(description="스도쿠 알고리즘 벤치마크")
    ap.add_argument("--num", type=int, default=100, help="난이도별 퍼즐 수 (기본 100)")
    ap.add_argument("--repeat", type=int, default=5, help="퍼즐당 반복 횟수 (기본 5)")
    ap.add_argument("--timeout", type=float, default=10.0, help="1회 풀이 제한 시간(초) (기본 10)")
    ap.add_argument("--seed", type=int, default=2026, help="퍼즐 생성 시드")
    ap.add_argument("--puzzle-file", default="puzzles.csv",
                    help="퍼즐 CSV(difficulty,puzzle). 없으면 생성 후 저장")
    ap.add_argument("--outdir", default="results", help="결과 저장 폴더")
    ap.add_argument("--skip", nargs="*", default=[], choices=list(ALGORITHMS),
                    help="제외할 알고리즘 (예: --skip Backtracking)")
    args = ap.parse_args()

    for s in args.skip:
        ALGORITHMS.pop(s)

    puzzles = load_or_make(args.puzzle_file, args.num, args.seed)
    results = run_benchmark(puzzles, args.repeat, args.timeout)
    summary = summarize(results)
    print_table(summary)
    save_csvs(results, summary, args.outdir)
    plot_results(results, summary, args.outdir)


if __name__ == "__main__":
    main()
