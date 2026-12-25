#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

int main() {
    int t;
    cin >> t;

    while (t--) {
        int n, m;
        cin >> n >> m;

        vector<pair<int, string>> v(n);

        for (int i = 0; i < n; i++) {
            string s;
            cin >> s;

            int cnt = count(s.begin(), s.end(), '#');
            v[i] = {cnt, s};
        }

        sort(v.begin(), v.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });

        bool ok = true;

        for (int i = 0; i < n - 1 && ok; i++) {
            for (int j = 0; j < m; j++) {
                if (v[i].second[j] == '#' && v[i + 1].second[j] != '#') {
                    ok = false;
                    break;
                }
            }
        }

        cout << (ok ? "YES" : "NO") << endl;
    }

    return 0;
}