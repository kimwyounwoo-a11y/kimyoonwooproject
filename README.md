----재현방법---------
pip install matplotlib                # (선택) 그래프 PNG를 만들려면 먼저 설치
python3 sudoku_benchmark.py                        # 난이도별 100개, 5회 반복
python3 sudoku_benchmark.py --num 20 --repeat 3    # 빠른 점검
python3 sudoku_benchmark.py --puzzle-file puzzles.csv  # 같은 퍼즐 세트 재사용


실험에 쓴 입력데이터는 puzzle.csv에 나와 있다.
